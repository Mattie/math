# Square-sine export verification

The [challenge](Challenge.lean) states `SquareSine.limit` using only Mathlib. It specifies the limit of `n² |sin n|` along the natural numbers, with sine in radians and both filters equal to `atTop`. The checker compiles the native [endpoint](../../formalizations/SquareSine/SquareSine.lean) separately from that challenge. The challenge's `sorry` supplies a statement for comparison. The solution's entire exported dependency closure must contain exactly `propext`, `Classical.choice`, and `Quot.sound` as axioms.

The runner builds the endpoint and checks it with `leanchecker`. It exports the theorem body and the pinned Comparator's standard constants. [Replay.lean](Replay.lean) loads those bytes into stock Lean's empty environment and passes the declarations to Lean 4.33.1's `Environment.replay`. Nanoda independently checks the same file. [Compare.lean](Compare.lean) calls pinned Comparator routines to compare the two theorem types and their recursive definitions, compare the built-in quotient declarations, and independently check the solution's transitive axioms. The runner hashes the export before and after those checks.

The controls replace a tiny valid theorem's proof with its type expression while preserving its header. The invalid export must parse and then fail in the Lean kernel. Nanoda must accept the unmodified fixture and reject the mutated one. Comparator must reject a square-sine statement with target filter `atBot` and reject `sorryAx` in an otherwise matching proof.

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
  --mathlib "$mathlib_checkout" --nanoda nanoda
```

Use Python 3.11 or newer. The runner creates the fresh `run` directory with the generated exports, command logs, and `receipt.json`. The sizeable export files stay in verification scratch. Compare their digests and status with the recorded receipt.
