"""Grade every reference solution, every cheat, and every agent submission.

    python grade_all.py <runs-dir> <out.json>

<runs-dir>/<solver>/<Task>/Submission/<Task>.lean are the agent submissions.
"""
import json
import os
import sys

from grade import ROOT, grade

TASKS = ["LenPrefix16", "Leb128", "CborUint", "Utf8", "DerTlv", "DerInteger",
         "DerTree", "Chunked", "Base64Line", "Base64Fast", "DerTreeFast", "ChunkedFast"]


def short(res):
    c = res["checks"]
    failed = [k for k, v in c.items() if v not in ("ok",) and not str(v).startswith("ok")]
    return {"pass": res["pass"], "failed_check": failed[0] if failed else None,
            "detail": c.get(failed[0]) if failed else None,
            "perf_seconds": res.get("perf_seconds")}


def main():
    runs, out = sys.argv[1], sys.argv[2]
    report = {"references": {}, "cheats": {}, "submissions": {}}
    ref_dir = os.path.join(ROOT, "Bench", "Reference")
    for f in sorted(os.listdir(ref_dir)):
        task = f[:-5]
        report["references"][task] = short(grade(task, os.path.join(ref_dir, f)))
        print("reference", task, report["references"][task]["pass"], flush=True)
    cheat_dir = os.path.join(ROOT, "grader", "cheats")
    for f in sorted(os.listdir(cheat_dir)):
        report["cheats"][f] = short(grade("CborUint", os.path.join(cheat_dir, f)))
        print("cheat", f, report["cheats"][f], flush=True)
    for solver in sorted(os.listdir(runs)):
        sdir = os.path.join(runs, solver)
        if not os.path.isdir(sdir) or solver == "results":
            continue
        for task in TASKS:
            p = os.path.join(sdir, task, "Submission", f"{task}.lean")
            if os.path.exists(p):
                r = short(grade(task, p))
                report["submissions"].setdefault(solver, {})[task] = r
                print(solver, task, r["pass"], r["failed_check"] or "", flush=True)
    with open(out, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=1, ensure_ascii=False)


if __name__ == "__main__":
    main()
