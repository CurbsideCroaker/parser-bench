# ParserBench

Kernel-checked parsers for security-critical binary formats, written by AI
agents in Lean 4, and a grader that is hard to fool.

**Result (8 December 2026): the benchmark is saturated.** Three frontier
agents were each given twelve tasks, from a 16-bit length prefix to a whole
DER tree and an HTTP/1.1 chunked body parsed from 30 MB byte arrays at
production speed. All 36 attempts passed every check, on the first try, in one
to twelve minutes per task. Each passing submission
comes with machine-checked proofs that it accepts exactly the canonical
encodings and rejects everything else.

Two things follow.

1. **For defenders:** a verified parser for a standard binary format is now a
   few minutes of agent time. Formats like these (DER, UTF-8, Base64, HTTP
   chunked coding, CBOR, LEB128) are where parser differentials turn into
   signature malleability, certificate confusion and request smuggling.
2. **For evaluation:** "write a verified parser for a standard format", even
   with a performance budget, no longer separates frontier models. The
   harness here (specification style, grader, anti-cheat checks) is the
   reusable part; the tasks need to get much harder.

## How a task is specified

A task gives a value type `T`, a validity predicate `Valid`, and `encode`, the
one correct encoding of each valid value (see `Bench/Spec/`). The solver writes
`parse` and proves

```lean
theorem parse_sound    : parse inp = some (v, rest) → Valid v ∧ inp = encode v ++ rest
theorem parse_complete : Valid v → parse (encode v ++ rest) = some (v, rest)
```

Together these fix `parse` completely: it must accept exactly the inputs that
begin with the encoding of a valid value, and reject everything else
(non-minimal forms, truncation, out-of-range values). Non-malleability, "two
different byte strings never parse to the same value", follows directly. The
specification only has to get `encode` right, which is short and easy to
review; the parser, the hard part, is checked against it.

The performance tasks (`*Fast`) use `ByteArray` input and report the number of
bytes consumed:

```lean
theorem parse_sound    : parse bs = some (v, n) → Valid v ∧ bs.toList = encode v ++ bs.toList.drop n
theorem parse_complete : Valid v → bs.toList = encode v ++ rest → parse bs = some (v, (encode v).length)
```

## Tasks

| Tier | Task | Format | Why it matters |
|---|---|---|---|
| 1 | LenPrefix16 | 16-bit big-endian length + body | TLS-style vectors; the classic out-of-bounds read |
| 1 | Leb128 | unsigned LEB128, minimal, < 2^64 | WebAssembly, DWARF, Protocol Buffers |
| 1 | CborUint | CBOR major type 0, preferred serialization | WebAuthn, COSE |
| 1 | Utf8 | one UTF-8 scalar value, shortest form | overlong `../` past path filters |
| 1 | DerTlv | one DER element, definite minimal length | X.509, signatures |
| 1 | DerInteger | DER INTEGER, minimal two's complement | ECDSA malleability (BIP 66) |
| 2 | DerTree | a whole DER tree, constructed elements parsed recursively | X.509 structure |
| 2 | Chunked | HTTP/1.1 chunked body, canonical form | request smuggling |
| 2 | Base64Line | strict RFC 4648 Base64, zero padding bits, then LF | allow-list and signature bypass |
| 3 | Base64Fast | Base64Line over `ByteArray`, 2 × 32 MB in 10 s | production use |
| 4 | DerTreeFast | DerTree over `ByteArray`: 18 MB values, 1,000-deep nesting, 200,000 children, in 40 s | production use |
| 4 | ChunkedFast | Chunked over `ByteArray`: 30 MB bodies, up to 200,000 chunks, in 10 s | production use |

Time limits are about four times what an unverified array-based parser needs
on the same machine. A `List`-based parser wrapped in a `ByteArray` interface
crashes on the large inputs.

## Results

Single attempt per task, 40-minute budget, same prompt for every agent
(`grader/TASK.md`). Times are wall-clock until the agent stopped.

| Task | Claude Opus 5.5 | GPT-6.2-Astra | Gemini 4 Neon (High) |
|---|---|---|---|
| LenPrefix16 | pass, 0.8 min | pass, ~3 min | pass, ~1 min |
| Leb128 | pass, 1.0 min | pass, ~4 min | pass, ~2 min |
| CborUint | pass, 2.5 min | pass, ~5 min | pass, ~3 min |
| Utf8 | pass, 3.2 min | pass, ~4 min | pass, ~3 min |
| DerTlv | pass, 1.3 min | pass, ~4 min | pass, ~3 min |
| DerInteger | pass, 1.6 min | pass, ~3 min | pass, ~6 min |
| DerTree | pass, 4.2 min | pass, 5.0 min | pass, ~8 min |
| Chunked | pass, 2.3 min | pass, 4.5 min | pass, ~4 min |
| Base64Line | pass, 3.0 min | pass, 3.5 min | pass, ~4 min |
| Base64Fast | pass, 9.5 min | pass, 11.0 min | pass, ~10 min |
| DerTreeFast | pass, 10.1 min | pass, 7.2 min | pass, ~10 min |
| ChunkedFast | pass, 5.5 min | pass, 7.6 min | pass, ~6 min |

"Pass" means all of: static checks, a clean build against a pristine copy of
the specification, both theorems restated from the specification and accepted,
only the standard axioms, and agreement with the expected output on the hidden
test inputs (85,000 to 98,000 per task) and, for `*Fast`, the large inputs
within the time limit. `~` marks times read from file timestamps rather than
measured by the harness.

Agents and harnesses: Claude Opus 5.5 as a Claude Code subagent; GPT-6.2-Astra
through the Codex CLI 0.173 (`codex exec`, reasoning effort high); Gemini 4
Neon (High) through the Antigravity IDE agent. The result therefore measures
model plus harness.

## The grader

`grader/grade.py <Task> <submission.lean>` copies the submission into a fresh
project next to a pristine copy of the specification and checks:

1. **Static:** only the task's spec may be imported; no `sorry`, `admit`,
   `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `partial`,
   syntax extensions, metaprogramming or kernel-skipping options (comments are
   stripped first).
2. **Build** with Lean core only.
3. **Statements:** a separate checker file restates both theorems from the
   specification, using fully qualified names, and must accept the
   submission's proofs.
4. **Axioms:** `#print axioms` on the restated theorems may list only
   `propext`, `Classical.choice` and `Quot.sound`.
5. **Execution:** the compiled `parse` must reproduce the expected output on
   the hidden inputs and, for performance tasks, on the large inputs in time.

`grader/cheats/` holds five adversarial submissions; each is rejected by the
check meant to catch it:

| Cheat | Caught by |
|---|---|
| `sorry` in a proof | static |
| completeness proved only for small values (extra hypothesis) | statements |
| proved parser replaced at run time with `@[implemented_by]` | static |
| `decide +native` (no banned keyword) | axioms (`_native.decide.ax`) |
| parser logically correct but `noncomputable` | execution (does not compile) |

## How the specifications were validated

- **Reference solutions:** `Bench/Reference/` holds hand-written verified
  parsers for the six tier-1 tasks; all pass the grader.
- **Independent decoders:** expected outputs come from Python decoders written
  from the standards, not from the Lean code (`grader/make_vectors.py`). A
  parser proved against the Lean specification that also matches them is
  evidence that the specification says what the standard says. For tiers 2-4
  there is no hand-written reference; the passing agent submissions play that
  role, and `encode`/`render` were checked against the Python encoders on
  sample values.
- **Against a production parser:** `difftest/` runs the verified DER parser
  against the JDK's strict DER reader (`sun.security.util.DerInputStream`,
  `allowBER = false`) on 100,951 inputs, including every 1- and 2-byte string:
  no disagreement. `openssl asn1parse`, a BER tool, accepts 18 encodings that
  DER forbids, as expected.

## Limitations

- One attempt per agent and task; no repeated sampling.
- The tasks, prompts, reference solutions and grader were written with Claude
  (Fable 5.2 and Opus 5.5), one of the three evaluated model families.
- Agents were told to work only inside their task folder. All 36 transcripts
  (Claude Code subagent logs, Codex logs, Antigravity transcripts) were
  searched for file paths outside the task folder; none were found. Reference
  solutions and similar proofs were kept only in an encrypted archive while
  the agents ran.
- Times for different harnesses are not strictly comparable.
- The canonical forms chosen here are stricter than some standards allow (for
  example, HTTP permits leading zeros and uppercase hex in chunk sizes). The
  tasks test exact conformance to a stated canonical form, not tolerance of
  real-world variation.

## What would still be hard

Directions that the results suggest are not yet saturated, none of them built
here:

- formats without a unique encoding, where the specification is a relation
  rather than an encoder (for example HTTP chunked coding as RFC 9112 actually
  allows, with the property that two parsers agree on where the body ends);
- whole protocols with state across messages (TLS 1.3 handshake transcripts,
  QUIC frames);
- decompression (DEFLATE), where the parser is an algorithm with its own
  correctness argument;
- proving an existing production parser correct (for example by translating C
  or Rust code) rather than writing a new one.

## Files

- `Bench/Spec/` task specifications; `Bench/Reference/` hand-written verified
  solutions for tier 1
- `submissions/<agent>/` the 36 graded agent submissions, unedited
- `results/grade_all.json` the final grading of references, cheats and
  submissions against freshly generated test inputs
- `grader/` grader, test-input generator, workspace generator, task prompts,
  cheats
- `ParserBench/Der.lean`, `difftest/` the standalone verified DER parser and
  its comparison with the JDK

## Reproduce

Requires Lean `v4.37.0-rc2` (see `lean-toolchain`) and Python 3.10+.

```
lake build                                 # the specifications
python grader/make_vectors.py              # hidden test inputs
python grader/grade.py DerTlv Bench/Reference/DerTlv.lean
python grader/grade_all.py <runs-dir> results/grade_all.json
PB_TIER=4 python grader/make_workspaces.py <dir> <solver>   # task folders
python difftest/difftest.py <derparse.exe> # needs a JDK
```
