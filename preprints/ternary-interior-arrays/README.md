# Exact counts of ternary digit arrays in a chain of powers of four

Ryan Matthew Casper · December 20, 2026

[Paper](paper.pdf) · [TeX source](paper.tex) · [Lean statements](lean/Challenge.lean) · [Proof](lean/Solution.lean) · [Verification](VERIFY.md) · [Citation](CITATION.cff)

We count arrays of $n$ ternary columns in $4^{e3^j}$ for $0\le j\le J$. We align the rows by removing the units digit and the zeros immediately above it in each power. All digits below the interval must be zero or one.

For $J\ge3$ cubings and $n\ge1$ columns, the first three rows of an admissible array determine all but the highest ternary digit of its cubic coefficient. The numbers of distinct arrays at one coefficient and in all are

$$
3^{2n}(2^J-1) \qquad\text{and}\qquad 3^{3n-1}(2^J-1).
$$

These counts concern an interior cut with a small signed remainder. Write $a=1+v_3(e)$ and let $x$ be the least residue of $(4^e-1)/3^a$ modulo $3^a$. The interval starts at column $2a-1+p$, counting from zero, with $p+n\le a$. We assume

$$
8x^3 = S+3^pc \pmod{3^{p+n}}, \qquad 3^{2J}|S|\le 3^p.
$$

One choice of $a,p$ works for every coefficient $c$, and we choose one $x$ for each coefficient. The same $x$ then realizes every permitted array for that coefficient, at arbitrarily large exponents. At widths $n\ge J\ge3$, Theorem 2 characterizes the existence of an array with only digits zero and one. The results leave the digits above the interval unrestricted.

## Reproduction

Run `tectonic paper.tex` in this directory to typeset the paper. The supplied PDF was built with Tectonic 0.15.0. See [verification instructions](VERIFY.md) for the pinned proof environment, main declarations and scope of the checks.

OpenAI Astra agents assisted substantially with mathematical development, Lean formalization, manuscript preparation, and review. The paper and software are distributed under the [MIT license](LICENSE).
