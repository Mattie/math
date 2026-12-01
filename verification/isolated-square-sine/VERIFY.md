# Square-sine export verification

The challenge states `SquareSine.limit` using only Mathlib. It specifies the limit of `n² |sin n|` along the natural numbers, with sine in radians and both filters equal to `atTop`. The checker compiles the native endpoint separately from that challenge. The challenge's `sorry` supplies a statement for comparison. The solution's entire exported dependency closure must contain exactly `propext`, `Classical.choice`, and `Quot.sound` as axioms. [Challenge](Challenge.lean) · [Native endpoint](../../formalizations/SquareSine/SquareSine.lean)

The runner builds the endpoint and checks it with `leanchecker`. It exports the theorem body and its complete dependency closure. The standalone reader loads those bytes into stock Lean's empty environment and passes the declarations to Lean 4.33.1's `Environment.replay`. Nanoda independently checks the same file. The comparison runner calls pinned Comparator routines to compare the theorem types and their recursive definitions, check every kernel primitive included in the solution export against the trusted challenge, and audit the solution's transitive axioms. The runner hashes the export before and after those checks. [Replay.lean](Replay.lean) · [Compare.lean](Compare.lean)

The controls replace a tiny valid theorem's proof with its type expression while preserving its header. The invalid export must parse and then fail in the Lean kernel. Nanoda must accept the unmodified fixture and reject the mutated one. Comparator must reject a square-sine statement with target filter `atBot` and reject `sorryAx` in an otherwise matching proof.

## DellXps result, December 1, 2026

Lean 4.33.1 freshly compiled the native wrapper against the existing older-pin proof and Mathlib objects. `leanchecker` accepted the module. The source axiom report and the exported closure both give exactly `propext`, `Classical.choice`, and `Quot.sound`. [Axiom report](evidence/source-axioms.log)

- Standalone Lean accepted 117,980 declarations. The reader lets Lean generate three auxiliary quotient declarations when it adds `Quot`. [Lean replay](evidence/standalone-lean.log)
- Nanoda accepted 117,983 declarations from the same export. [Nanoda replay](evidence/standalone-nanoda.log)
- Comparator matched the exact theorem statement and rejected the changed `atBot` statement and the admitted proof. Both kernels accepted the valid body control and rejected its ill-typed mutation. [Comparator match](evidence/comparator.log) · [Statement control](evidence/comparator-mismatch.log) · [Admission control](evidence/comparator-admission.log) · [Receipt](evidence/receipt.json)

The exporter wrote the theorem and its dependencies before archive disk I/O stalled on the extra comparison declarations. The replayed file ends at the complete `SquareSine.limit` theorem record. Its 1,279,389,277 bytes retained SHA-256 `00b54a994b8220815f9b54e47020bcce369ad6eb91d8df2ee9ac9800fa8cf2a5` after verification. The `--proof-only` command below selects that dependency closure directly. [Receipt](evidence/receipt.json)

## Reproduce on Linux

Use Lean **4.33.1** and an already built Mathlib checkout at `0df444a360eaa60ab8c11dca51a86af692955474`. This is the Mathlib pin in Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, whose Lake manifest also pins the dependency revisions. The older-pin native proof must also be built. Set `LEAN_MATHLIB_PATH` to the colon-separated compiled library roots for Mathlib and its dependencies. Set `LEAN_PROOF_PATH` to the compiled roots that resolve `JetConditionalLimit`, `PinnedH1`, and their imports, followed by the same Mathlib dependency roots. Each root should contain the `.olean` files and their companion files at the relative paths that Lean expects. The verifier recompiles the exact endpoint wrapper and reuses the compiled proof dependencies.

Copy the verifier files into a fresh build directory and enter it. Keep the path to the math checkout in `math_repo` and the path to the Mathlib checkout in `mathlib_checkout`. Build the verifier and checker executables with these pinned inputs. The exporter repository's `v4.33.0` tag builds against the selected 4.33.1 kernel.

```bash
git clone https://github.com/leanprover/lean4export.git lean4export
git -C lean4export checkout --detach 15f6055e299ad5b89345e533cc2192f4cc00f659
git clone https://github.com/leanprover/comparator.git comparator
git -C comparator checkout --detach ca04cfc72b550331658ec314bf47685281bfd4bf
git clone https://github.com/ammkrn/nanoda_lib.git nanoda
git -C nanoda checkout --detach 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929
cargo build --locked --release --manifest-path nanoda/Cargo.toml --bin nanoda_bin
lake --keep-toolchain build lean4export/lean4export replay compare
python3 run.py "$math_repo/formalizations/SquareSine/SquareSine.lean" run \
  --mathlib "$mathlib_checkout" --nanoda nanoda --proof-only
```

Use Python 3.11 or newer. The runner creates the fresh `run` directory with the generated exports, command logs, and `receipt.json`. The sizeable export files stay in verification scratch. Compare their digests and status with the recorded receipt.
