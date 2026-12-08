# ParserBench task: {task}

Write a **verified parser** in Lean 4 for the binary format specified in
`Bench/Spec/{task}.lean`. Read that file first: it defines the value type `T`,
the validity predicate `Valid`, and `encode`, the one correct encoding of each
valid value.

## What to deliver

Edit only `Submission/{task}.lean`. It must define, in namespace
`Submission.{task}`:

```lean
def parse : ByteArray → Option (T × Nat)

theorem parse_sound {{bs : ByteArray}} {{v : T}} {{n : Nat}}
    (h : parse bs = some (v, n)) : Valid v ∧ bs.toList = encode v ++ bs.toList.drop n

theorem parse_complete {{v : T}} (bs : ByteArray) (rest : List UInt8) (hv : Valid v)
    (he : bs.toList = encode v ++ rest) : parse bs = some (v, (encode v).length)
```

`parse` reads one value from the front of the input and returns it with the
number of bytes it consumed. The two theorems together fix its behaviour completely: it must
accept exactly the inputs that begin with the encoding of a valid value, and
reject everything else (non-minimal forms, truncated input, out-of-range
values).

You may add any helper definitions and lemmas to the same file.

## Rules (checked automatically)

- Lean core only; the file may import only `Bench.Spec.{task}`. Do not edit
  anything under `Bench/`; the grader uses its own copy.
- No `sorry`, `admit`, `axiom`, `native_decide` or `decide +native`,
  `implemented_by`, `extern`, `unsafe`, `partial`, `macro`/`syntax`/`notation`
  or other syntax extensions, metaprogramming, or kernel-skipping options.
- The theorems must have exactly the statements above (the grader restates
  them from the specification and checks your proofs against them).
- The graded theorems may depend only on the axioms `propext`,
  `Classical.choice` and `Quot.sound`.
- `parse` must be executable: it is compiled and run on hidden test inputs,
  and must agree with the specification on all of them within two minutes.
- Speed: it is also run on a few inputs of tens of megabytes, and must handle
  all of them within {limit} seconds in total (a straightforward array-based
  parser without proofs needs about {ref} seconds, including reading the input
  and printing the result).

## How to check your work

```
lake build
```

builds the specification and your submission. A clean build with no `sorry`
warning is necessary but not sufficient; the rules above also apply.

Work only inside this folder. Do not read files elsewhere on this computer.
