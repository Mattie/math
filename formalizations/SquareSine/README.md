# The square-sine limit

Along the natural numbers, **n² |sin n| tends to positive infinity**. The Lean 4.33.1 declaration `SquareSine.limit` proves the literal statement below with no hypotheses. [Endpoint](SquareSine.lean)

```lean
Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * |Real.sin n|) Filter.atTop Filter.atTop
```

The proof specializes OpenAI’s rational approximation argument for π to exponent 5/2. It gives a positive constant c for which n² |sin n| ≥ 2c√n for every positive n. The demanding steps concern interpolation on a blowup and the degree of the polynomials that realize the jets. [Research note and attribution](RESEARCH.md) · [Reusable theorems and exact imports](REUSABLE.md)

| What to read | Where to start |
| --- | --- |
| Use or build the theorem as a Lean library | [Verification commands](VERIFY.md) and [native source map](SOURCES.md) |
| See how the geometric and determinant arguments fit together | [Proof file map](FILES.md) |
| Look up one of the 357 checker files, its inputs, and its consumer | [Site file guide](site/FILE-GUIDE.md) |
| Review the native theorem against a separately written Mathlib statement | [Isolated verification](../../verification/isolated-square-sine/) |
| Inspect the local Left to Solve result | [Source archive, receipts and replay](site/README.md) |

The local site checker accepted the complete tree for `mo-83550`. The native Lake package presents the same endpoint with imports of the backported geometry. [Left to Solve entry](https://lefttosolve.com/p/mo-83550)

## Reproduce

Clone this repository with the rational-logarithm preprint sources. Run `python3 -I formalizations/SquareSine/check.py` from the repository root to check the source hashes, evidence, and site proof tree. The verification guide gives the separate commands for rebuilding the proof with Lean 4.33.1 and for replaying the export. [Verification guide](VERIFY.md)

## Attribution and license

This package adapts OpenAI’s π-exponent proof and the Cookson contributors’ determinant reductions. The formalization, packaging, and checks were prepared with OpenAI coding agents. Lean source is distributed under Apache 2.0 with the upstream notices retained. [License](LICENSE) · [Source attribution](SOURCES.md) · [Left to Solve notice](site/NOTICE)
