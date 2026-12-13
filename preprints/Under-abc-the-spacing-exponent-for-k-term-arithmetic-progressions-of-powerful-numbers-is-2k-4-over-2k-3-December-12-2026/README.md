# Under abc, the spacing exponent for k-term arithmetic progressions of powerful numbers is (2k−4)/(2k−3) for k ≥ 4

Ryan Matthew Casper · December 12, 2026

How small can the common difference of an arithmetic progression of powerful numbers be relative to its first term?

Assuming the abc conjecture over the rationals, we match the upper spacing exponent of Bajpai, Bennett, and Chan for every length $k\ge 4$. For four terms this raises the conditional lower exponent from $3/5$ to $4/5$.

[Paper (PDF)](paper.pdf) · [LaTeX source](build/main.tex) · [Lean companion](../../formalizations/PowerfulProgressions/README.md) · [Verification record](VERIFY.md) · [Citation](CITATION.cff)

Lean verifies Theorem 1. The declaration `spacing_upper` proves unconditionally that the Pell construction attains the power exponent. The manuscript uses Surroca’s theorem for the marked-point estimate in equation (1). Lean derives that estimate for consecutive offsets by adapting the finite differences of Bajpai, Bennett, and Chan.

Theorem 2 improves the logarithmic saving unconditionally. For $s=2k-3$, one sequence saves every fixed logarithmic power below $4/s$, up from $2/s$. The construction uses Hughes’s simultaneous Pell congruences and adapts Kalmynin’s estimate for shifted primes. The proof of Theorem 2 and the limit following equation (2) appear only in the paper.

## Reproduction

From this directory, check the published files with Python 3.11 or later and rebuild the manuscript with Tectonic 0.15.0.

```sh
python3 -I scripts/check-publication.py
tectonic --untrusted --outdir . build/main.tex
```

Tectonic writes `main.pdf`. The distributed copy is named `paper.pdf`. PDF metadata and TeX resources can affect the output bytes.

## Credits and rights

OpenAI Astra and Sol agents assisted with mathematical development, literature searches, Lean formalization, manuscript preparation and review. Claude Opus and Muse Wonder assisted with review. The mathematical sources are listed in the paper.

Copyright © 2026 Ryan Matthew Casper. No additional license is granted for the manuscript or companion code. Dependencies retain their own licenses.
