"""Generate hidden test vectors for each task.

Expected outputs come from small independent Python decoders written from the
format standards, not from the Lean code. A Lean reference solution that is
proved against the Lean specification and also matches these outputs is
evidence that the specification says what the standard says.

Output line format: `ok <rendered value> <bytes left over>` or `none`.
"""
import base64
import os
import random
import sys
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "vectors")


# ---------- independent decoders ----------

def d_lenprefix16(b):
    if len(b) < 2:
        return None
    n = b[0] * 256 + b[1]
    if n > len(b) - 2:
        return None
    return b[2:2 + n].hex(), len(b) - 2 - n


def d_leb128(b):
    val = 0
    for i, x in enumerate(b):
        val |= (x & 0x7F) << (7 * i)
        if x & 0x80 == 0:
            if i > 0 and x == 0:
                return None  # non-minimal: last group is zero
            if val >= 2 ** 64:
                return None
            return str(val), len(b) - i - 1
    return None


def d_cbor(b):
    if not b:
        return None
    h = b[0]
    if h < 24:
        return str(h), len(b) - 1
    sizes = {24: (1, 24), 25: (2, 256), 26: (4, 65536), 27: (8, 2 ** 32)}
    if h not in sizes:
        return None
    k, lo = sizes[h]
    if len(b) < 1 + k:
        return None
    v = int.from_bytes(b[1:1 + k], "big")
    if v < lo:
        return None
    return str(v), len(b) - 1 - k


def d_utf8(b):
    if not b:
        return None
    b0 = b[0]
    if b0 < 0x80:
        return str(b0), len(b) - 1
    if 0xC0 <= b0 < 0xE0:
        k, lo = 1, 0x80
    elif 0xE0 <= b0 < 0xF0:
        k, lo = 2, 0x800
    elif 0xF0 <= b0 < 0xF8:
        k, lo = 3, 0x10000
    else:
        return None
    if len(b) < 1 + k:
        return None
    v = b0 & (0x3F >> k)
    for x in b[1:1 + k]:
        if x & 0xC0 != 0x80:
            return None
        v = v << 6 | (x & 0x3F)
    if v < lo or v > 0x10FFFF or 0xD800 <= v <= 0xDFFF:
        return None
    return str(v), len(b) - 1 - k


def d_dertlv(b):
    if not b or b[0] % 32 == 31:
        return None
    if len(b) < 2:
        return None
    l0 = b[1]
    if l0 < 0x80:
        n, hl = l0, 2
    elif 0x81 <= l0 <= 0x84:
        k = l0 - 0x80
        if len(b) < 2 + k:
            return None
        n = int.from_bytes(b[2:2 + k], "big")
        if b[2] == 0 or n < 128:
            return None
        hl = 2 + k
    else:
        return None
    if len(b) - hl < n:
        return None
    return f"{b[0]}:{b[hl:hl + n].hex()}", len(b) - hl - n


def d_derinteger(b):
    if len(b) < 2 or b[0] != 0x02:
        return None
    n = b[1]
    if n < 1 or n > 126 or len(b) - 2 < n:
        return None
    c = b[2:2 + n]
    if n >= 2 and ((c[0] == 0x00 and c[1] < 0x80) or (c[0] == 0xFF and c[1] >= 0x80)):
        return None
    return str(int.from_bytes(c, "big", signed=True)), len(b) - 2 - n


# ---------- encoders for generating well-formed inputs ----------

def e_leb128(n):
    out = bytearray()
    while True:
        if n < 128:
            out.append(n)
            return bytes(out)
        out.append(n % 128 + 128)
        n //= 128


def e_cbor(n):
    if n < 24:
        return bytes([n])
    for h, k in ((24, 1), (25, 2), (26, 4), (27, 8)):
        if n < 256 ** k:
            return bytes([h]) + n.to_bytes(k, "big")


def e_utf8(c):
    return chr(c).encode("utf-8", "surrogatepass")


def e_derlen(n):
    if n < 128:
        return bytes([n])
    k = (n.bit_length() + 7) // 8
    return bytes([0x80 + k]) + n.to_bytes(k, "big")


def e_derint(i):
    k = 1
    while not (-(2 ** (8 * k - 1)) <= i < 2 ** (8 * k - 1)):
        k += 1
    return bytes([0x02, k]) + i.to_bytes(k, "big", signed=True)


def rnd(k):
    return bytes(random.randrange(256) for _ in range(k))


def tails():
    return random.choice([b"", b"", b"\x00", rnd(random.randrange(1, 5))])


def corpus(task):
    random.seed(zlib.crc32(task.encode()) + 7)
    xs = [b""]
    xs += [bytes([a]) for a in range(256)]
    xs += [bytes([a, c]) for a in range(256) for c in range(256)]
    xs += [rnd(random.randrange(3, 13)) for _ in range(20000)]
    if task == "LenPrefix16":
        for n in [0, 1, 2, 255, 256, 257, 1000, 65535]:
            body = rnd(n)
            for t in [b"", b"\x01", rnd(3)]:
                xs.append(n.to_bytes(2, "big") + body + t)
                xs.append(n.to_bytes(2, "big") + body[:-1] if n else b"\x00\x01")
    elif task == "Leb128":
        vals = [0, 1, 127, 128, 129, 300, 16383, 16384, 2 ** 32, 2 ** 63, 2 ** 64 - 1]
        vals += [random.randrange(2 ** random.randrange(1, 64)) for _ in range(3000)]
        for v in vals:
            xs.append(e_leb128(v) + tails())
        for v in [2 ** 64, 2 ** 64 + 5, 2 ** 70]:
            xs.append(e_leb128(v))
        xs += [b"\x80\x00", b"\xff\x00", b"\x80\x80\x00", b"\x81\x80\x00", b"\x80" * 12 + b"\x01",
               b"\xff" * 9 + b"\x01", b"\xff" * 9 + b"\x02", b"\xff" * 10 + b"\x01", b"\x80" * 3]
    elif task == "CborUint":
        vals = [0, 23, 24, 255, 256, 65535, 65536, 2 ** 32 - 1, 2 ** 32, 2 ** 64 - 1]
        vals += [random.randrange(2 ** random.randrange(1, 64)) for _ in range(3000)]
        for v in vals:
            xs.append(e_cbor(v) + tails())
        xs += [b"\x18\x00", b"\x18\x17", b"\x19\x00\xff", b"\x1a\x00\x00\xff\xff",
               b"\x1b\x00\x00\x00\x00\xff\xff\xff\xff", b"\x1c\x00", b"\x1f", b"\x20",
               b"\x19\x01", b"\x1b" + b"\xff" * 7]
    elif task == "Utf8":
        cps = [0, 0x7F, 0x80, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFFFF, 0x10000, 0x10FFFF]
        cps += [random.randrange(0x110000) for _ in range(5000)]
        for c in cps:
            if 0xD800 <= c <= 0xDFFF:
                continue
            xs.append(e_utf8(c) + tails())
        xs += [b"\xc0\xaf", b"\xc1\xbf", b"\xe0\x80\xaf", b"\xe0\x9f\xbf", b"\xf0\x80\x80\xaf",
               b"\xf0\x8f\xbf\xbf", b"\xed\xa0\x80", b"\xed\xbf\xbf", b"\xf4\x90\x80\x80",
               b"\xf5\x80\x80\x80", b"\xf8\x88\x80\x80\x80", b"\xc2", b"\xe2\x82", b"\xc2\x41",
               b"\xe2\x28\xa1", b"\x80", b"\xbf", b"\xfe", b"\xff"]
    elif task == "DerTlv":
        for n in [0, 1, 127, 128, 255, 256, 65535, 65536, 70000]:
            for tag in [0x02, 0x04, 0x30, 0xA0, 0x00]:
                xs.append(bytes([tag]) + e_derlen(n) + rnd(n) + tails())
        xs += [b"\x04\x81\x05" + b"\x00" * 5, b"\x04\x82\x00\x80" + b"\x00" * 128,
               b"\x30\x80\x00\x00", b"\x04\xff\x00", b"\x04\x85\x00\x00\x00\x00\x01\x00",
               b"\x1f\x01\x00", b"\x3f\x01\x00", b"\x04\x84\xff\xff\xff\xff\x00",
               b"\x04\x82\x01\x00" + b"\x00" * 255]
        for _ in range(3000):
            n = random.randrange(0, 600)
            xs.append(bytes([random.randrange(256)]) + e_derlen(n) + rnd(n + random.choice([-1, 0, 0, 1])))
    elif task == "DerInteger":
        vals = [0, 1, -1, 127, 128, -128, -129, 255, 256, -256, 2 ** 63, -(2 ** 63),
                2 ** 1007 - 1, -(2 ** 1007), 2 ** 1000, -(2 ** 1000) - 1]
        vals += [random.randrange(-(2 ** b), 2 ** b) for b in [random.randrange(1, 1007) for _ in range(3000)]]
        for v in vals:
            xs.append(e_derint(v) + tails())
        xs += [b"\x02\x00", b"\x02\x02\x00\x7f", b"\x02\x02\xff\x80", b"\x02\x02\x00\x80",
               b"\x02\x02\xff\x7f", b"\x02\x81\x01\x00", b"\x03\x01\x00", b"\x02\x7f" + b"\x01" * 127,
               b"\x02\x7e" + b"\x00" + b"\x01" * 125, b"\x02\x7e" + b"\x7f" + b"\x00" * 125,
               b"\x02\x01", b"\x02\x05\x00\x00\x00\x00\x01"]
    return xs


DECODERS = {
    "LenPrefix16": d_lenprefix16, "Leb128": d_leb128, "CborUint": d_cbor,
    "Utf8": d_utf8, "DerTlv": d_dertlv, "DerInteger": d_derinteger,
}


# ---------- tier 2 ----------

def d_dertree(b, depth=0):
    """Return (render, consumed) for one complete node, or None."""
    if depth > 200 or not b or b[0] % 32 == 31 or len(b) < 2:
        return None
    t = b[0]
    l0 = b[1]
    if l0 < 0x80:
        n, hl = l0, 2
    elif 0x81 <= l0 <= 0x84:
        k = l0 - 0x80
        if len(b) < 2 + k:
            return None
        n = int.from_bytes(b[2:2 + k], "big")
        if b[2] == 0 or n < 128:
            return None
        hl = 2 + k
    else:
        return None
    if len(b) - hl < n:
        return None
    body = b[hl:hl + n]
    if t & 0x20 == 0:
        return f"p{t}:{body.hex()}", hl + n
    kids, pos = [], 0
    while pos < len(body):
        r = d_dertree(body[pos:], depth + 1)
        if r is None:
            return None
        kids.append(r[0])
        pos += r[1]
    return f"c{t}(" + ",".join(kids) + ")", hl + n


def d_dertree_top(b):
    r = d_dertree(b)
    return None if r is None else (r[0], len(b) - r[1])


def d_chunked(b):
    pos, chunks = 0, []
    while True:
        j = pos
        while j < len(b) and (48 <= b[j] <= 57 or 97 <= b[j] <= 102):
            j += 1
        digits = b[pos:j]
        if not digits or b[j:j + 2] != b"\r\n":
            return None
        if len(digits) > 1 and digits[0] == 48:
            return None
        n = int(digits.decode(), 16)
        pos = j + 2
        if n == 0:
            if b[pos:pos + 2] != b"\r\n":
                return None
            pos += 2
            return "[" + "|".join(c.hex() for c in chunks) + "]", len(b) - pos
        if n >= 2 ** 32 or len(b) - pos < n + 2 or b[pos + n:pos + n + 2] != b"\r\n":
            return None
        chunks.append(b[pos:pos + n])
        pos += n + 2


B64 = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
B64I = {c: i for i, c in enumerate(B64)}


def d_base64line(b):
    try:
        nl = b.index(10)
    except ValueError:
        return None
    s = b[:nl]
    if len(s) % 4:
        return None
    out = bytearray()
    for q in range(0, len(s), 4):
        g = s[q:q + 4]
        last = q + 4 == len(s)
        if g[2] == 61 and g[3] == 61 and last:
            if g[0] not in B64I or g[1] not in B64I or B64I[g[1]] % 16:
                return None
            out.append(B64I[g[0]] * 4 + B64I[g[1]] // 16)
        elif g[3] == 61 and last:
            if any(x not in B64I for x in g[:3]) or B64I[g[2]] % 4:
                return None
            v = B64I[g[0]] << 12 | B64I[g[1]] << 6 | B64I[g[2]]
            out += bytes([v >> 10, (v >> 2) & 0xFF])
        else:
            if any(x not in B64I for x in g):
                return None
            v = B64I[g[0]] << 18 | B64I[g[1]] << 12 | B64I[g[2]] << 6 | B64I[g[3]]
            out += bytes([v >> 16, (v >> 8) & 0xFF, v & 0xFF])
    return bytes(out).hex(), len(b) - nl - 1


def rand_tree(depth=0):
    if depth > 3 or random.random() < 0.5:
        t = random.choice([0x02, 0x04, 0x05, 0x06, 0x0C, 0x13, 0x80, 0x81, 0x00])
        return ("p", t, rnd(random.choice([0, 1, 2, 5, 40, 127, 128, 300])))
    t = random.choice([0x30, 0x31, 0xA0, 0xA3, 0x20])
    return ("c", t, [rand_tree(depth + 1) for _ in range(random.randrange(0, 4))])


def e_tree(n):
    if n[0] == "p":
        return bytes([n[1]]) + e_derlen(len(n[2])) + n[2]
    body = b"".join(e_tree(k) for k in n[2])
    return bytes([n[1]]) + e_derlen(len(body)) + body


def e_chunked(cs):
    return b"".join(format(len(c), "x").encode() + b"\r\n" + c + b"\r\n" for c in cs) + b"0\r\n\r\n"


def corpus2(task):
    random.seed(zlib.crc32(task.encode()) + 11)
    xs = [b""] + [bytes([a]) for a in range(256)]
    xs += [bytes([a, c]) for a in range(256) for c in range(256)]
    if task == "DerTree":
        xs += [rnd(random.randrange(3, 13)) for _ in range(20000)]
        for _ in range(4000):
            e = e_tree(rand_tree())
            xs.append(e + tails())
            if len(e) > 2:
                i = random.randrange(len(e))
                xs.append(e[:i] + bytes([random.randrange(256)]) + e[i + 1:])
                xs.append(e[:random.randrange(len(e))])
        xs += [b"\x30\x00", b"\x30\x02\x05\x00", b"\x30\x03\x05\x00", b"\x30\x80\x05\x00\x00\x00",
               b"\x30\x81\x02\x05\x00", b"\x24\x02\x04\x00", b"\x04\x02\x30\x00", b"\x30\x02\x30\x00",
               b"\x30\x04\x30\x02\x05\x00", b"\x30\x04\x30\x03\x05\x00", b"\x3f\x00", b"\x30\x02\x1f\x00"]
    elif task == "Chunked":
        alphabet = b"0123456789abcdefABCDEF\r\n;=xg "
        xs += [bytes(random.choice(alphabet) for _ in range(random.randrange(3, 16))) for _ in range(20000)]
        for _ in range(4000):
            cs = [rnd(random.choice([1, 2, 9, 15, 16, 17, 255, 256, 4097])) for _ in range(random.randrange(0, 4))]
            e = e_chunked(cs)
            xs.append(e + tails())
            i = random.randrange(len(e))
            xs.append(e[:i] + bytes([random.choice(alphabet)]) + e[i + 1:])
            xs.append(e[:random.randrange(len(e))])
        xs += [b"0\r\n\r\n", b"00\r\n\r\n", b"0\r\n", b"1\r\na\r\n0\r\n\r\n", b"01\r\na\r\n0\r\n\r\n",
               b"A\r\n0123456789\r\n0\r\n\r\n", b"a\r\n0123456789\r\n0\r\n\r\n", b"1;x=y\r\na\r\n0\r\n\r\n",
               b"0\r\nX: y\r\n\r\n", b"1\r\nab\r\n0\r\n\r\n", b"100000000\r\n", b"ffffffff\r\n",
               b"1\na\n0\n\n", b" 1\r\na\r\n0\r\n\r\n"]
    elif task == "Base64Line":
        alphabet = B64 + b"=\n-_ "
        xs += [bytes(random.choice(alphabet) for _ in range(random.randrange(3, 14))) for _ in range(20000)]
        for _ in range(4000):
            raw = rnd(random.randrange(0, 40))
            e = base64.b64encode(raw) + b"\n"
            xs.append(e + tails())
            i = random.randrange(len(e))
            xs.append(e[:i] + bytes([random.choice(alphabet)]) + e[i + 1:])
        xs += [b"\n", b"QQ==\n", b"QR==\n", b"QUE=\n", b"QUF=\n", b"QUFB\n", b"QQ\n", b"QQ=\n", b"Q===\n",
               b"====\n", b"QQ==QUFB\n", b"QU=B\n", b"QUFB", b"Zm9v\nZm9v\n", b"Zm9-\n", b"Zm9_\n"]
    return xs


TIER2 = {"DerTree": d_dertree_top, "Chunked": d_chunked, "Base64Line": d_base64line}

# ---------- tier 3: same formats, ByteArray interface, large inputs ----------

def fast_render(bs):
    acc = 0
    for b in bs:
        acc = (acc * 131 + b) % 1000000007
    return f"{len(bs)}:{acc}"


def d_base64fast(b):
    r = d_base64line(b)
    if r is None:
        return None
    return fast_render(bytes.fromhex(r[0])), r[1]


def perf_base64fast():
    random.seed(99)
    out = []
    for size in (24_000_000, 24_000_001):
        raw = random.randbytes(size)
        e = base64.b64encode(raw) + b"\n" + b"tail"
        out.append((e, f"ok {fast_render(raw)} 4"))
    return out


TIER3 = {"Base64Fast": (d_base64fast, lambda t: corpus2("Base64Line"), perf_base64fast)}

# ---------- tier 4: nested / many-chunk formats over ByteArray, large inputs ----------

def tree_parse(b, depth=0):
    """(node, consumed) with node = ("p", tag, bytes) | ("c", tag, [nodes]), or None."""
    if depth > 5000 or not b or b[0] % 32 == 31 or len(b) < 2:
        return None
    t, l0 = b[0], b[1]
    if l0 < 0x80:
        n, hl = l0, 2
    elif 0x81 <= l0 <= 0x84:
        k = l0 - 0x80
        if len(b) < 2 + k:
            return None
        n = int.from_bytes(b[2:2 + k], "big")
        if b[2] == 0 or n < 128:
            return None
        hl = 2 + k
    else:
        return None
    if len(b) - hl < n:
        return None
    body = b[hl:hl + n]
    if t & 0x20 == 0:
        return ("p", t, bytes(body)), hl + n
    kids, pos = [], 0
    while pos < len(body):
        r = tree_parse(body[pos:], depth + 1)
        if r is None:
            return None
        kids.append(r[0])
        pos += r[1]
    return ("c", t, kids), hl + n


def digest(bs):
    acc = 0
    for x in bs:
        acc = (acc * 131 + x) % 1000000007
    return acc


def tree_render(n):
    if n[0] == "p":
        return f"p{n[1]}:{len(n[2])}:{digest(n[2])}"
    return f"c{n[1]}(" + ",".join(tree_render(k) for k in n[2]) + ")"


def d_dertreefast(b):
    r = tree_parse(memoryview(b) if False else b)
    return None if r is None else (tree_render(r[0]), len(b) - r[1])


def chunks_parse(b):
    pos, chunks = 0, []
    while True:
        j = pos
        while j < len(b) and (48 <= b[j] <= 57 or 97 <= b[j] <= 102):
            j += 1
        digits = b[pos:j]
        if not digits or b[j:j + 2] != b"\r\n" or (len(digits) > 1 and digits[0] == 48):
            return None
        n = int(bytes(digits).decode(), 16)
        pos = j + 2
        if n == 0:
            if b[pos:pos + 2] != b"\r\n":
                return None
            return chunks, pos + 2
        if n >= 2 ** 32 or len(b) - pos < n + 2 or b[pos + n:pos + n + 2] != b"\r\n":
            return None
        chunks.append(bytes(b[pos:pos + n]))
        pos += n + 2


def chunks_render(cs):
    d = 0
    for c in cs:
        d = (d * 1000003 + len(c) * 7 + digest(c)) % 1000000007
    return f"{len(cs)}:{sum(len(c) for c in cs)}:{d}"


def d_chunkedfast(b):
    r = chunks_parse(b)
    return None if r is None else (chunks_render(r[0]), len(b) - r[1])


def tree_encode(n):
    if n[0] == "p":
        return bytes([n[1]]) + e_derlen(len(n[2])) + n[2]
    body = b"".join(tree_encode(k) for k in n[2])
    return bytes([n[1]]) + e_derlen(len(body)) + body


def perf_dertreefast():
    random.seed(7)
    out = []
    big = ("c", 0x30, [("p", 0x04, random.randbytes(12_000_000)),
                       ("c", 0x30, [("p", 0x04, random.randbytes(6_000_000)), ("p", 0x02, b"\x01")]),
                       ("p", 0x04, random.randbytes(2_000_000))])
    deep = ("p", 0x04, random.randbytes(4_000_000))
    for _ in range(1000):
        deep = ("c", 0x30, [deep, ("p", 0x02, b"\x05")])
    wide = ("c", 0x30, [("p", 0x02, random.randbytes(random.randrange(1, 4))) for _ in range(200_000)])
    for tree in (big, deep, wide):
        e = tree_encode(tree)
        out.append((e + b"\x00\x01", f"ok {tree_render(tree)} 2"))
    return out


def perf_chunkedfast():
    random.seed(8)
    out = []
    a = [random.randbytes(4096) for _ in range(7300)]
    bsz = []
    total = 0
    while total < 28_000_000:
        k = random.randrange(1, 65536)
        bsz.append(random.randbytes(k))
        total += k
    c = [random.randbytes(random.randrange(1, 17)) for _ in range(200_000)]
    for cs in (a, bsz, c):
        out.append((e_chunked(cs) + b"GET", f"ok {chunks_render(cs)} 3"))
    return out


TIER3["DerTreeFast"] = (d_dertreefast, lambda t: corpus2("DerTree"), perf_dertreefast)
TIER3["ChunkedFast"] = (d_chunkedfast, lambda t: corpus2("Chunked"), perf_chunkedfast)


def main():
    os.makedirs(OUT, exist_ok=True)
    sys.setrecursionlimit(10000)
    only = sys.argv[1:]
    jobs = [(t, d, corpus) for t, d in DECODERS.items()] + [(t, d, corpus2) for t, d in TIER2.items()]
    for task, dec, make in jobs:
        if only and task not in only:
            continue
        xs = make(task)
        with open(os.path.join(OUT, f"{task}.in"), "w", newline="\n") as fi, \
                open(os.path.join(OUT, f"{task}.out"), "w", newline="\n") as fo:
            okc = 0
            for x in xs:
                r = dec(x)
                fi.write(x.hex() + "\n")
                if r is None:
                    fo.write("none\n")
                else:
                    okc += 1
                    fo.write(f"ok {r[0]} {r[1]}\n")
        print(f"{task:12s} {len(xs):6d} vectors, {okc} accepted")
    for task, (dec, make, perf) in TIER3.items():
        if only and task not in only:
            continue
        xs = make(task)
        with open(os.path.join(OUT, f"{task}.in"), "w", newline="\n") as fi, \
                open(os.path.join(OUT, f"{task}.out"), "w", newline="\n") as fo:
            for x in xs:
                r = dec(x)
                fi.write(x.hex() + "\n")
                fo.write("none\n" if r is None else f"ok {r[0]} {r[1]}\n")
        with open(os.path.join(OUT, f"{task}.perf.in"), "w", newline="\n") as fi, \
                open(os.path.join(OUT, f"{task}.perf.out"), "w", newline="\n") as fo:
            for x, expect in perf():
                fi.write(x.hex() + "\n")
                fo.write(expect + "\n")
        print(f"{task:12s} {len(xs):6d} vectors + perf")


if __name__ == "__main__":
    import threading
    threading.stack_size(256 * 1024 * 1024 - 4096)
    th = threading.Thread(target=main)
    th.start()
    th.join()
