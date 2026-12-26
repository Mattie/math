# A uniform lower bound of order (log N)² for digit changes in the first N digits of π

Ryan Matthew Casper · December 23, 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean statements and proofs](lean/proof/PiHeadline.lean) · [Verification](VERIFY.md)

For every sufficiently large N and every integer base b ≥ 2, more than (log N)²/10 adjacent pairs differ among the first N fractional digits of π. In base two, each of zero and one occurs more than (log N)²/10 times. An isolated one can give two changes. To keep the same constant for the number of ones we cut immediately after each one. Interchanging the digits gives the result for zeros. These lower bounds leave the limiting frequency open.

For each C > 4 and all sufficiently small ε > 0, at most C ε⁻² log(1/ε) distinct reduced fractions p/q with q ≥ 2 satisfy |π − p/q| ≤ q^(−2−ε). All logarithms here are natural.

## Reading the paper

Theorems 1 and 18 use the same interpolation estimate. Section 7 derives it by counting zeros on a product of curves. Section 8 uses the denominator of the approximation furnished by a string of equal digits to enlarge the circle in the determinant estimate. Section 9 treats arbitrary denominators. Both theorems are formalized in Lean.

Theorem 4 concerns the least order of a real affine relation on simultaneous digit blocks of π and its powers. Sections 11 and 12 give the general proof. The Lean proof covers one binary block of π with starting position O(N) and a bounded number of changed bits.

## Reproduction

For the formal proofs follow the [Lean guide](lean/README.md). To build the paper, run the following command three times in this directory with TeX Live 2026 or a compatible distribution. The source includes its bibliography and needs no external figures.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
```

[SHA256SUMS](SHA256SUMS) lists the distributed files other than the checksum list itself. Check it before rebuilding the PDF.

## Rights

© 2026 Ryan Matthew Casper. All rights reserved in the manuscript, including the PDF and LaTeX source. The [MIT license](lean/LICENSE-MIT) applies to the original code specified in the [Lean guide](lean/README.md). Incorporated sources retain their respective licenses and [notices](lean/NOTICE).
