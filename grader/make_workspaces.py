"""Create one clean workspace per (solver, task).

    python make_workspaces.py <out-dir> <solver> [<solver> ...]
"""
import os
import shutil
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TIER1 = ["LenPrefix16", "Leb128", "CborUint", "Utf8", "DerTlv", "DerInteger"]
TIER2 = ["DerTree", "Chunked", "Base64Line"]
TIER3 = ["Base64Fast"]
TIER4 = ["DerTreeFast", "ChunkedFast"]
PERF = {"Base64Fast": (10, 2), "ChunkedFast": (10, 2.5), "DerTreeFast": (40, 11)}
EXTRA_SPECS = {"Base64Fast": ["Base64Line.lean"], "DerTreeFast": ["DerTree.lean"], "ChunkedFast": ["Chunked.lean"]}
TASKS = {"2": TIER2, "3": TIER3, "4": TIER4}.get(os.environ.get("PB_TIER"), TIER1)

TEMPLATE_BYTES = """import Bench.Spec.{task}

namespace Submission.{task}
open Bench.{task}

def parse : ByteArray → Option (T × Nat) :=
  fun _ => none -- replace with a real parser

theorem parse_sound {{bs : ByteArray}} {{v : T}} {{n : Nat}}
    (h : parse bs = some (v, n)) : Valid v ∧ bs.toList = encode v ++ bs.toList.drop n := by
  sorry

theorem parse_complete {{v : T}} (bs : ByteArray) (rest : List UInt8) (hv : Valid v)
    (he : bs.toList = encode v ++ rest) : parse bs = some (v, (encode v).length) := by
  sorry

end Submission.{task}
"""

TEMPLATE = """import Bench.Spec.{task}

namespace Submission.{task}
open Bench.{task}

def parse : List UInt8 → Option (T × List UInt8) :=
  fun _ => none -- replace with a real parser

theorem parse_sound {{inp rest : List UInt8}} {{v : T}}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  sorry

theorem parse_complete {{v : T}} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  sorry

end Submission.{task}
"""

LAKEFILE = """name = "task"
version = "0.1.0"
defaultTargets = ["Bench", "Submission"]

[[lean_lib]]
name = "Bench"
globs = ["Bench.Spec.+"]

[[lean_lib]]
name = "Submission"
globs = ["Submission.+"]
"""


def make(out, solver, task):
    d = os.path.join(out, solver, task)
    if os.path.exists(d):
        shutil.rmtree(d)
    os.makedirs(os.path.join(d, "Bench", "Spec"))
    os.makedirs(os.path.join(d, "Submission"))
    names = ["Common.lean", f"{task}.lean"] + EXTRA_SPECS.get(task, [])
    for name in names:
        shutil.copy(os.path.join(ROOT, "Bench", "Spec", name), os.path.join(d, "Bench", "Spec", name))
    shutil.copy(os.path.join(ROOT, "lean-toolchain"), d)
    with open(os.path.join(d, "lakefile.toml"), "w", encoding="utf-8", newline="\n") as f:
        f.write(LAKEFILE)
    with open(os.path.join(d, "Submission", f"{task}.lean"), "w", encoding="utf-8", newline="\n") as f:
        f.write((TEMPLATE_BYTES if task in PERF else TEMPLATE).format(task=task))
    with open(os.path.join(ROOT, "grader", "TASK_BYTES.md" if task in PERF else "TASK.md"), encoding="utf-8") as f:
        lim, ref = PERF.get(task, (0, 0))
        md = f.read().format(task=task, limit=lim, ref=ref)
    with open(os.path.join(d, "TASK.md"), "w", encoding="utf-8", newline="\n") as f:
        f.write(md)


def main():
    out = sys.argv[1]
    for solver in sys.argv[2:]:
        for task in TASKS:
            make(out, solver, task)
    print("ok")


if __name__ == "__main__":
    main()
