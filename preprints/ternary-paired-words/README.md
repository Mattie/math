# Sharp width bounds for paired ternary coefficients in a chain of powers of four

Ryan Matthew Casper · December 20, 2026

[Paper](paper.pdf) · [TeX](paper.tex) · [Theorem statements](lean/Challenge.lean) · [Proof](lean/Solution.lean) · [Verification](VERIFY.md) · [Citation](CITATION.cff)

In [Exact counts of ternary digit arrays in a chain of powers of four](../ternary-interior-arrays/README.md) we gave a criterion for the low ternary digits of a power of four and its successive cubes to omit 2 under a remainder condition. Here we solve the resulting system for seven, eight and nine powers when the cubic coefficient has paired digits. A binary word of length $m$, read from the low end first as a base-nine integer $P$, specifies the coefficient $8P$ modulo $3^n$. Each letter encodes a ternary pair, either `00` or `22`.

| Number of powers | Width $n$ | Forbidden factors, also including their complements |
|---|---|---|
| Seven | $n \ge 1$ | None |
| Eight | $n \ge 2m+10$ | `0011100`, `00111100`, and `00011` followed by any number of copies of `0011` and then `000` |
| Nine | $n \ge 2m+12$ | `00011`, `00111` |

The factors are tested in the word padded with **three zeros at each end**. No length bound on forbidden factors suffices for eight powers. The last two width bounds are sharp at every length from two and four respectively.

For $J+1$ powers put $a=1+v_3(e)$ and $U_j=(4^{e3^j}-1)/3^{a+j}$ for $0\le j\le J$. Write $x$ for the least nonnegative residue of $U_0$ modulo $3^a$. The test decides existence of $e>0$ and $p\ge0$ with $p+n\le a$ and

$$
8x^3\equiv S+3^p(8P)\pmod{3^{p+n}},\qquad 3^{2J}|S|\le 3^p,
$$

such that the first $2a-1+p+n$ ternary digits of every $U_j$, starting at the units digit, are all zero or one. The coefficient is prescribed in $8x^3$. The low residue $x$ may depend on the coefficient. No digits above this interval are constrained.

## Reproduction

Run `tectonic paper.tex` to build the PDF and `python scripts/check.py` to reproduce the finite calculations with Python 3.10 or later. The [verification guide](VERIFY.md) gives the Lean commands and matches the paper to its proofs.

OpenAI Astra agents assisted substantially with mathematical development, Lean formalization, manuscript preparation, and review. The original text and software in this package are distributed under the [MIT license](LICENSE).
