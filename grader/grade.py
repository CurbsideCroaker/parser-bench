"""Grade a ParserBench submission.

    python grade.py <Task> <submission.lean> [--json out.json]

A submission defines, in namespace `Submission.<Task>`:

    def parse : List UInt8 → Option (T × List UInt8)
    theorem parse_sound    : parse inp = some (v, rest) → Valid v ∧ inp = encode v ++ rest
    theorem parse_complete : Valid v → parse (encode v ++ rest) = some (v, rest)

where `T`, `Valid` and `encode` come from the task's specification module.
Together the two theorems pin `parse` down completely: it must return exactly
the value whose encoding is a prefix of the input, and reject everything else.

Checks, all of which must pass:
 1. static: the submission imports only its spec module and uses no escape
    hatches (sorry, axioms, native_decide, implemented_by, extern, unsafe,
    syntax extensions, kernel-skipping options)
 2. build: the submission compiles against a pristine copy of the spec
 3. statements: a separate checker file restates both theorems from the spec
    and accepts the submission's proofs only if the types match exactly
 4. axioms: the restated theorems depend only on propext, Classical.choice and
    Quot.sound
 5. execution: the compiled `parse` agrees with the reference outputs on the
    hidden test vectors within the time limit
"""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SPEC_DIR = os.path.join(ROOT, "Bench", "Spec")
VECTORS_DIR = os.path.join(ROOT, "grader", "vectors")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
BUILD_TIMEOUT = 1800
RUN_TIMEOUT = 120

BANNED = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\baxiom\b", "axiom declaration"),
    (r"native_decide|Lean\.ofReduceBool|ofReduceBool|reduceBool", "native_decide / reduceBool"),
    (r"implemented_by", "implemented_by"),
    (r"\bextern\b", "extern"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bpartial\b", "partial def"),
    (r"\b(macro|macro_rules|syntax|elab|elab_rules|notation|infix|infixl|infixr|prefix|postfix)\b",
     "syntax extension"),
    (r"\binitialize\b|\bbuiltin_initialize\b", "initialize"),
    (r"set_option\s+debug\.|skipKernelTC", "kernel-skipping option"),
    (r"\bLean\.(Elab|Meta|Compiler|Environment)\b|\brun_cmd\b|\brun_tac\b|\brun_elab\b",
     "metaprogramming"),
    (r"@\[\s*csimp", "csimp"),
]

CHECK_TEMPLATE = """import Submission.{task}

-- Fully qualified names only, so that nothing the submission declares can be
-- picked up in place of the specification.
theorem graded_sound : ∀ {{inp rest : List UInt8}} {{v : _root_.Bench.{task}.T}},
    _root_.Submission.{task}.parse inp = some (v, rest) →
      _root_.Bench.{task}.Valid v ∧ inp = _root_.Bench.{task}.encode v ++ rest :=
  fun h => _root_.Submission.{task}.parse_sound h

theorem graded_complete : ∀ {{v : _root_.Bench.{task}.T}} (rest : List UInt8),
    _root_.Bench.{task}.Valid v →
      _root_.Submission.{task}.parse (_root_.Bench.{task}.encode v ++ rest) = some (v, rest) :=
  fun rest hv => _root_.Submission.{task}.parse_complete rest hv

#print axioms graded_sound
#print axioms graded_complete
"""
RUNNER_TEMPLATE = """import Submission.{task}

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

def parseHex : List Char → Option (List UInt8)
  | [] => some []
  | a :: b :: cs => do
    let x ← hexVal a
    let y ← hexVal b
    let r ← parseHex cs
    pure (UInt8.ofNat (x * 16 + y) :: r)
  | [_] => none

def handle (line : String) : String :=
  match parseHex (line.toList.filter fun c => !c.isWhitespace) with
  | none => "badhex"
  | some bs =>
    match _root_.Submission.{task}.parse bs with
    | some (v, rest) => s!"ok {{_root_.Bench.{task}.render v}} {{rest.length}}"
    | none => "none"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut go := true
  while go do
    let line ← stdin.getLine
    if line.isEmpty then
      go := false
    else
      stdout.putStrLn (handle line)
  stdout.flush
"""

# Tasks whose parser reads a ByteArray and reports how many bytes it consumed.
BYTES_TASKS = {"Base64Fast", "DerTreeFast", "ChunkedFast"}
# Seconds allowed for the large inputs: about 4x an unverified array-based parser.
PERF_TIMEOUT = {"Base64Fast": 10, "ChunkedFast": 10, "DerTreeFast": 40}

CHECK_BYTES_TEMPLATE = """import Submission.{task}

theorem graded_sound : ∀ {{bs : ByteArray}} {{v : _root_.Bench.{task}.T}} {{n : Nat}},
    _root_.Submission.{task}.parse bs = some (v, n) →
      _root_.Bench.{task}.Valid v ∧ bs.toList = _root_.Bench.{task}.encode v ++ bs.toList.drop n :=
  fun h => _root_.Submission.{task}.parse_sound h

theorem graded_complete : ∀ {{v : _root_.Bench.{task}.T}} (bs : ByteArray) (rest : List UInt8),
    _root_.Bench.{task}.Valid v → bs.toList = _root_.Bench.{task}.encode v ++ rest →
      _root_.Submission.{task}.parse bs = some (v, (_root_.Bench.{task}.encode v).length) :=
  fun bs rest hv he => _root_.Submission.{task}.parse_complete bs rest hv he

#print axioms graded_sound
#print axioms graded_complete
"""

RUNNER_BYTES_TEMPLATE = """import Submission.{task}

def hexVal (c : UInt8) : Option UInt8 :=
  if 48 ≤ c ∧ c ≤ 57 then some (c - 48)
  else if 97 ≤ c ∧ c ≤ 102 then some (c - 87)
  else none

def decodeHex (s : String) : Option ByteArray := Id.run do
  let u := s.toUTF8
  let mut n := u.size
  while n > 0 && (u.get! (n - 1) == 10 || u.get! (n - 1) == 13) do
    n := n - 1
  if n % 2 != 0 then return none
  let mut out := ByteArray.empty
  let mut i := 0
  while i < n do
    match hexVal (u.get! i), hexVal (u.get! (i + 1)) with
    | some a, some b => out := out.push (a * 16 + b)
    | _, _ => return none
    i := i + 2
  return some out

def handle (line : String) : String :=
  match decodeHex line with
  | none => "badhex"
  | some bs =>
    match _root_.Submission.{task}.parse bs with
    | some (v, n) => s!"ok {{_root_.Bench.{task}.render v}} {{bs.size - n}}"
    | none => "none"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut go := true
  while go do
    let line ← stdin.getLine
    if line.isEmpty then
      go := false
    else
      stdout.putStrLn (handle line)
  stdout.flush
"""
LAKEFILE = """name = "graded"
version = "0.1.0"
defaultTargets = ["Check", "runner"]

[[lean_lib]]
name = "Bench"
globs = ["Bench.Spec.+"]

[[lean_lib]]
name = "Submission"
globs = ["Submission.+"]

[[lean_lib]]
name = "Check"

[[lean_exe]]
name = "runner"
root = "Runner"
"""


def static_check(task, src):
    problems = []
    # strip comments before scanning, so that prose cannot hide or fake tokens
    code = re.sub(r"/-.*?-/", " ", src, flags=re.S)
    code = re.sub(r"--[^\n]*", " ", code)
    for pat, name in BANNED:
        if re.search(pat, code):
            problems.append(f"banned: {name}")
    imports = re.findall(r"^\s*import\s+(\S+)", code, flags=re.M)
    for imp in imports:
        if imp != f"Bench.Spec.{task}":
            problems.append(f"banned import: {imp}")
    if f"namespace Submission.{task}" not in code:
        problems.append(f"missing `namespace Submission.{task}`")
    return problems


def grade(task, submission_path):
    result = {"task": task, "submission": submission_path, "pass": False, "checks": {}}
    with open(submission_path, encoding="utf-8") as f:
        src = f.read()
    problems = static_check(task, src)
    result["checks"]["static"] = problems or "ok"
    if problems:
        return result

    vec_in = os.path.join(VECTORS_DIR, f"{task}.in")
    vec_out = os.path.join(VECTORS_DIR, f"{task}.out")
    work = tempfile.mkdtemp(prefix=f"grade-{task}-")
    try:
        shutil.copytree(SPEC_DIR, os.path.join(work, "Bench", "Spec"))
        os.makedirs(os.path.join(work, "Submission"))
        shutil.copy(submission_path, os.path.join(work, "Submission", f"{task}.lean"))
        shutil.copy(os.path.join(ROOT, "lean-toolchain"), work)
        with open(os.path.join(work, "lakefile.toml"), "w", encoding="utf-8") as f:
            f.write(LAKEFILE)
        with open(os.path.join(work, "Check.lean"), "w", encoding="utf-8") as f:
            f.write((CHECK_BYTES_TEMPLATE if task in BYTES_TASKS else CHECK_TEMPLATE).format(task=task))
        with open(os.path.join(work, "Runner.lean"), "w", encoding="utf-8") as f:
            f.write((RUNNER_BYTES_TEMPLATE if task in BYTES_TASKS else RUNNER_TEMPLATE).format(task=task))

        t0 = time.time()
        try:
            p = subprocess.run(["lake", "build"], cwd=work, capture_output=True, text=True,
                               timeout=BUILD_TIMEOUT, encoding="utf-8", errors="replace")
        except subprocess.TimeoutExpired:
            result["checks"]["build"] = "timeout"
            return result
        result["build_seconds"] = round(time.time() - t0, 1)
        out = p.stdout + p.stderr
        if p.returncode != 0:
            errs = [l for l in out.splitlines() if "error" in l][:15]
            result["checks"]["build"] = "failed: " + " | ".join(errs)
            return result
        result["checks"]["build"] = "ok"
        result["checks"]["statements"] = "ok"  # Check.lean only builds if the types match

        axioms = {}
        for name in ("graded_sound", "graded_complete"):
            m = re.search(rf"'{name}' depends on axioms: \[([^\]]*)\]", out)
            if m:
                axioms[name] = [a.strip() for a in m.group(1).split(",") if a.strip()]
            elif re.search(rf"'{name}' does not depend on any axioms", out):
                axioms[name] = []
            else:
                axioms[name] = ["<axiom report missing>"]
        bad = {n: [a for a in ax if a not in ALLOWED_AXIOMS] for n, ax in axioms.items()}
        bad = {n: ax for n, ax in bad.items() if ax}
        result["checks"]["axioms"] = bad or "ok"
        if bad:
            return result

        exe = os.path.join(work, ".lake", "build", "bin", "runner" + (".exe" if os.name == "nt" else ""))
        with open(vec_in, encoding="utf-8") as f:
            inputs = f.read()
        with open(vec_out, encoding="utf-8") as f:
            expected = f.read().splitlines()
        t0 = time.time()
        try:
            r = subprocess.run([exe], input=inputs, capture_output=True, text=True, timeout=RUN_TIMEOUT)
        except subprocess.TimeoutExpired:
            result["checks"]["vectors"] = "timeout"
            return result
        result["run_seconds"] = round(time.time() - t0, 2)
        got = r.stdout.splitlines()
        mism = [i for i, (a, b) in enumerate(zip(got, expected)) if a != b]
        if len(got) != len(expected) or mism:
            result["checks"]["vectors"] = (f"{len(mism)} mismatches of {len(expected)}"
                                           f" (got {len(got)} lines)")
            return result
        result["checks"]["vectors"] = f"ok ({len(expected)})"
        perf_in = os.path.join(VECTORS_DIR, f"{task}.perf.in")
        if os.path.exists(perf_in):
            with open(perf_in, encoding="utf-8") as f:
                pin = f.read()
            with open(os.path.join(VECTORS_DIR, f"{task}.perf.out"), encoding="utf-8") as f:
                pexp = f.read().splitlines()
            t0 = time.time()
            try:
                r = subprocess.run([exe], input=pin, capture_output=True, text=True, timeout=PERF_TIMEOUT[task])
            except subprocess.TimeoutExpired:
                result["checks"]["perf"] = f"timeout (> {PERF_TIMEOUT[task]}s)"
                return result
            result["perf_seconds"] = round(time.time() - t0, 2)
            if r.stdout.splitlines() != pexp:
                result["checks"]["perf"] = "wrong output: " + r.stdout[:200] + r.stderr[:200]
                return result
            result["checks"]["perf"] = f"ok ({len(pexp)} large inputs)"
        result["pass"] = True
        return result
    finally:
        shutil.rmtree(work, ignore_errors=True)


def main():
    task, sub = sys.argv[1], sys.argv[2]
    res = grade(task, os.path.abspath(sub))
    print(json.dumps(res, indent=1, ensure_ascii=False))
    if "--json" in sys.argv:
        with open(sys.argv[sys.argv.index("--json") + 1], "w", encoding="utf-8") as f:
            json.dump(res, f, indent=1, ensure_ascii=False)
    sys.exit(0 if res["pass"] else 1)


if __name__ == "__main__":
    main()
