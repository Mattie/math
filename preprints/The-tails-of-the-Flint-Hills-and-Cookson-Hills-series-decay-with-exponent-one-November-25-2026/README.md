# The tails of the Flint Hills and Cookson Hills series decay with exponent one

Ryan Matthew Casper · November 25, 2026

Both series have tails of size $N^{-1+o(1)}$. The note proves a general
two-sided estimate for a sine series with a rational phase shift when its
frequency has irrationality exponent two. Constants may depend on the
power slack and the series parameters, and apply at every positive cutoff.

- [Paper (PDF)](paper.pdf)
- [Manuscript source](build/main.tex)
- [Lean theorem and both examples](../../formalizations/FlintCooksonHills/SmallDivisors/Tail.lean)
- [Statement and proof map](VERIFY.md)

To rebuild the paper with Tectonic, run this command from this directory.

```console
tectonic --untrusted --outdir . build/main.tex
```

The command writes `main.pdf`. The distributed copy is named `paper.pdf`.

Check the publication files and frozen Lean inputs with

```console
python3 -I -B scripts/check-publication.py
```

The Lean companion is covered by the [Flint–Cookson package license](../../formalizations/FlintCooksonHills/LICENSE).
