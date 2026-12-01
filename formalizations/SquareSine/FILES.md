# How the files fit together

Read [SquareSine.lean](SquareSine.lean) first. It is one theorem application. Its argument and the theorem to which it is applied account for almost the whole project.

```text
OpenAI numerical ampleness + estimates on the marked curves
    → ampleness of the logarithmic blowup bundle
    → eventual surjectivity of jet restriction
                │
HomogeneousPullback + JetQuotient
    → homogeneous polynomials realizing those jets
                │
PinnedH1Inputs + PinnedH1
    → exact geometric input of the catalogue reduction
                │
JetConditionalLimit + PinProofs + six OMAReductions
    → full row rank contradicts analytic rank loss
    → rational approximation bound at exponent 5/2
    → nearest-integer bound + sine chord inequality
                │
           SquareSine.limit
```

The [native file-by-file notes](SOURCES.md) identify the role of the statement, each of the six reductions, the arithmetic and geometric modules, and the native audit. The [inherited module inventory](OAI-FILES.md) links all 829 OpenAI files in this proof and marks the 84 whose source changes for Lean 4.33.1. The [import examples](ReusableExamples.lean) show how to import the local Bézout, numerical ampleness, jet restriction and homogeneous pullback components. The reuse guide also identifies the Euler-degree theorem used when passing to a normalization.

## Where the site version branches

The two representations share the outer reductions. The native code supplies their geometric input through imported theorems. The restricted site proof opens that input into a tree. Start at file 009 and follow its children to read that construction. The proof then rejoins the same chain through files 008, 007, and 006. [Geometric input](site/FILE-GUIDE.md#step-009) · [Return to row independence](site/FILE-GUIDE.md#step-006)

| A reader looking for… | Start here |
| --- | --- |
| The bound on local intersection multiplicity | [010–014](site/FILE-GUIDE.md#step-010) |
| The passage from curve contact to initial forms | [018](site/FILE-GUIDE.md#step-018) |
| The general numerical criterion for ampleness | [030](site/FILE-GUIDE.md#step-030) |
| The actual blowup, section descent, and curve margin | [268](site/FILE-GUIDE.md#step-268) |
| The assembly of local polynomial witnesses | [026](site/FILE-GUIDE.md#step-026) |
| Truncation, rank loss, and the final two real estimates | [354–357](site/FILE-GUIDE.md#step-354) |

The [complete guide](site/FILE-GUIDE.md) gives all 357 files a mathematical description and parent/child links. After extraction, `notes/001.md` through `notes/357.md` also link directly to the corresponding Lean sources and display their respective targets.

## What checks what

| File | Question answered |
| --- | --- |
| [check.py](check.py) | Do the source hashes, recorded replay logs and site archive match the proof in this checkout? |
| [NativeAudit.lean](NativeAudit.lean) | Does the proof inhabit the literal limit and catalogue types, and what axioms do the limit and its geometric input use? |
| [site/check.py](site/check.py) | Does the archived tree close, with matching Lean sources, accepted receipts and reading notes? |
| [Challenge.lean](../../verification/isolated-square-sine/Challenge.lean) | What is the trusted target when only Mathlib is imported? Its placeholder supplies the comparison statement. |
| [Audit.lean](../../verification/isolated-square-sine/Audit.lean) | Which axioms does the native solution report before export? |
| [Compare.lean](../../verification/isolated-square-sine/Compare.lean) | Do the exported solution and trusted declaration agree under the comparator's configured checks? |
| [Replay.lean](../../verification/isolated-square-sine/Replay.lean) | Does stock Lean's kernel accept the declarations in the export? |
| [Control.lean](../../verification/isolated-square-sine/Control.lean) | Does the verifier distinguish a well-typed proof body from a deliberately malformed one? |
| [run.py](../../verification/isolated-square-sine/run.py) | What sources and tools were used, which checks actually ran, and did each give the expected result? |
