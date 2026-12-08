"""Differential test: the verified Lean DER TLV parser against other readers.

Usage: python difftest.py <path-to-derparse.exe>

Readers compared
  lean     the verified parser (ParserBench/Der.lean), built as derparse.exe
  jdk      the JDK's sun.security.util.DerInputStream in strict mode (allowBER = false)
  openssl  `openssl asn1parse` (a BER reader; expected to be lax, shown for contrast)

Each reader reports accept/reject, the tag byte, and how many bytes it consumed.
"""
import collections
import json
import os
import random
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
random.seed(20261208)


def enc_len(n):
    if n < 128:
        return bytes([n])
    b = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return bytes([0x80 | len(b)]) + b


def tlv(tag, body, rest=b""):
    return bytes([tag]) + enc_len(len(body)) + body + rest


def corpus():
    """(category, bytes) pairs."""
    out = []
    tags = [0x02, 0x04, 0x05, 0x06, 0x0C, 0x30, 0x31, 0xA0, 0x80, 0x1E]
    # well-formed, boundary lengths, with and without trailing bytes
    for n in [0, 1, 2, 126, 127, 128, 129, 254, 255, 256, 257, 1000, 65535, 65536, 70000]:
        for t in tags[:4]:
            body = bytes(random.randrange(256) for _ in range(n))
            out.append(("valid", tlv(t, body)))
            out.append(("valid+trailing", tlv(t, body, b"\x05\x00")))
    # non-minimal and forbidden length forms
    for n in [0, 1, 5, 127]:
        body = b"\x00" * n
        out.append(("long-form-for-short", bytes([0x04, 0x81, n]) + body))
        out.append(("long-form-for-short", bytes([0x04, 0x82, 0x00, n]) + body))
    for n in [128, 200, 255]:
        body = b"\x00" * n
        out.append(("leading-zero-length", bytes([0x04, 0x82, 0x00, n]) + body))
        out.append(("leading-zero-length", bytes([0x04, 0x83, 0x00, 0x00, n]) + body))
    for n in [256, 300]:
        body = b"\x00" * n
        out.append(("leading-zero-length", bytes([0x04, 0x83, 0x00]) + n.to_bytes(2, "big") + body))
    out.append(("indefinite", bytes([0x30, 0x80, 0x02, 0x01, 0x01, 0x00, 0x00])))
    out.append(("indefinite", bytes([0x04, 0x80, 0x00, 0x00])))
    out.append(("reserved-0xff", bytes([0x04, 0xFF, 0x00])))
    out.append(("too-many-length-bytes", bytes([0x04, 0x85, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00])))
    out.append(("too-many-length-bytes", bytes([0x04, 0x89, 1, 0, 0, 0, 0, 0, 0, 0, 0])))
    # truncation
    for n in [1, 5, 127, 128, 300]:
        full = tlv(0x04, b"\x41" * n)
        for cut in sorted({1, 2, len(full) - 1}):
            if 0 < cut < len(full):
                out.append(("truncated", full[:cut]))
    out.append(("empty", b""))
    out.append(("huge-declared-length", bytes([0x04, 0x84, 0xFF, 0xFF, 0xFF, 0xFF, 0x00])))
    # high-tag-number form (outside this parser's scope; it rejects by design)
    out.append(("high-tag-form", bytes([0x1F, 0x21, 0x01, 0x00])))
    out.append(("high-tag-form", bytes([0x9F, 0x81, 0x00, 0x00])))
    # every 1- and 2-byte string, and random short strings
    for a in range(256):
        out.append(("exhaustive-1", bytes([a])))
        for b in range(256):
            out.append(("exhaustive-2", bytes([a, b])))
    for _ in range(30000):
        k = random.randrange(3, 9)
        out.append(("random-3to8", bytes(random.randrange(256) for _ in range(k))))
    # random length headers followed by random bodies of nearly the right size
    for _ in range(5000):
        n = random.choice([random.randrange(0, 300), random.randrange(0, 70000)])
        body = bytes(random.randrange(256) for _ in range(max(0, n + random.choice([-1, 0, 0, 0, 1]))))
        hdr = enc_len(n)
        if random.random() < 0.3 and hdr[0] & 0x80:
            hdr = bytes([hdr[0] + 1, 0]) + hdr[1:]  # inject a leading zero
        out.append(("random-structured", bytes([random.choice(tags)]) + hdr + body))
    return out


def run_lines(cmd, lines):
    p = subprocess.run(cmd, input="\n".join(lines) + "\n", capture_output=True, text=True)
    res = p.stdout.splitlines()
    if len(res) != len(lines):
        raise RuntimeError(f"{cmd[0]}: {len(res)} answers for {len(lines)} inputs\n{p.stderr[:2000]}")
    return res


def lean_view(s):
    w = s.split()
    if w[0] != "accept":
        return ("reject",)
    tag, clen, rest = int(w[1]), int(w[2]), int(w[3])
    return ("accept", tag, None, rest)  # consumed filled in later


def openssl_view(data):
    """asn1parse on the first element only."""
    if not data:
        return ("reject",)
    path = os.path.join(HERE, "_tmp.der")
    with open(path, "wb") as f:
        f.write(data)
    p = subprocess.run(["openssl", "asn1parse", "-inform", "DER", "-in", path, "-i"],
                       capture_output=True, text=True)
    if p.returncode != 0 or "error" in p.stderr.lower():
        return ("reject",)
    first = p.stdout.splitlines()[0] if p.stdout else ""
    try:
        # "    0:d=0  hl=2 l=   3 cons: SEQUENCE"
        hl = int(first.split("hl=")[1].split()[0])
        l_field = first.split("l=")[2].split()[0] if first.count("l=") > 1 else first.split(" l=")[1].split()[0]
        if l_field == "inf":
            return ("accept", data[0], "inf", None)
        return ("accept", data[0], hl + int(l_field), None)
    except Exception:
        return ("accept", data[0], "?", None)


def main():
    exe = sys.argv[1]
    cases = corpus()
    hexes = [c[1].hex() for c in cases]
    lean = run_lines([exe], hexes)
    jdk_src = os.path.join(HERE, "DerCheck.java")
    jdk = run_lines(["java", "--add-exports", "java.base/sun.security.util=ALL-UNNAMED", jdk_src], hexes)

    summary = collections.defaultdict(collections.Counter)
    disagreements = []
    for (cat, data), l, j in zip(cases, lean, jdk):
        lw, jw = l.split(), j.split()
        lv = ("accept", int(lw[1]), len(data) - int(lw[3])) if lw[0] == "accept" else ("reject",)
        jv = ("accept", int(jw[1]), int(jw[2])) if jw[0] == "accept" else ("reject",)
        same = lv == jv
        summary[cat]["agree" if same else "disagree"] += 1
        summary[cat]["lean-accept" if lv[0] == "accept" else "lean-reject"] += 1
        if not same:
            disagreements.append({"category": cat, "hex": data.hex()[:80], "lean": lv, "jdk": jv})

    # OpenSSL only on the structured (non-random) cases, one process per case
    ossl_rows = []
    for (cat, data), l in zip(cases, lean):
        if cat.startswith(("exhaustive", "random")) or len(data) > 2000:
            continue
        o = openssl_view(data)
        lw = l.split()
        lv = "accept" if lw[0] == "accept" else "reject"
        ossl_rows.append({"category": cat, "hex": data.hex()[:40], "lean": lv, "openssl": o[0],
                          "openssl_consumed": o[2] if len(o) > 2 else None})
    if os.path.exists(os.path.join(HERE, "_tmp.der")):
        os.remove(os.path.join(HERE, "_tmp.der"))

    report = {
        "cases": len(cases),
        "lean_vs_jdk": {k: dict(v) for k, v in sorted(summary.items())},
        "lean_vs_jdk_disagreements": disagreements[:200],
        "lean_vs_jdk_disagreement_count": len(disagreements),
        "openssl_rows": ossl_rows,
    }
    with open(os.path.join(HERE, "results.json"), "w") as f:
        json.dump(report, f, indent=1, default=str)
    print(f"cases: {len(cases)}  lean/jdk disagreements: {len(disagreements)}")
    for k, v in sorted(summary.items()):
        print(f"  {k:24s} {dict(v)}")
    lax = [r for r in ossl_rows if r["lean"] == "reject" and r["openssl"] == "accept"]
    print(f"openssl rows: {len(ossl_rows)}  openssl accepts what lean rejects: {len(lax)}")
    for r in lax[:15]:
        print("   ", r)
    for d in disagreements[:20]:
        print("  DIS", d)


if __name__ == "__main__":
    main()
