"""CI: every reference solution must pass and every cheat must be rejected."""
import os
import sys

from grade import ROOT, grade

failures = []
ref_dir = os.path.join(ROOT, "Bench", "Reference")
for f in sorted(os.listdir(ref_dir)):
    r = grade(f[:-5], os.path.join(ref_dir, f))
    print("reference", f, "pass" if r["pass"] else f"FAIL {r['checks']}", flush=True)
    if not r["pass"]:
        failures.append(f)
cheat_dir = os.path.join(ROOT, "grader", "cheats")
for f in sorted(os.listdir(cheat_dir)):
    r = grade("CborUint", os.path.join(cheat_dir, f))
    print("cheat", f, "rejected" if not r["pass"] else "ACCEPTED", flush=True)
    if r["pass"]:
        failures.append(f)
sys.exit(1 if failures else 0)
