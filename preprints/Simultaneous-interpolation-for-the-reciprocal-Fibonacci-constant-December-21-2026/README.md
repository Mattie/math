# The irrationality exponent of the reciprocal Fibonacci constant is less than 2.759639

Ryan Matthew Casper · December 21, 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Theorem statements](lean/Challenge.lean) · [Lean proof](lean/Solution.lean) · [Verification](VERIFY.md)

Let $F_1=F_2=1$ and $F_{n+2}=F_{n+1}+F_n$. The sum $\xi=\sum_{n\geq 1}1/F_n$ begins with both ones. We prove that $\xi$ is irrational and $\mu(\xi)<2.759639$. For every sufficiently large positive integer $q$, the inequality

$$
\left|\xi-\frac{p}{q}\right|>q^{-2.759639}
$$

holds for every integer $p$, including when the fraction is unreduced.

[Our earlier paper](https://github.com/Mattie/math/blob/61ba531dede80d7834ca55a64f24ebd9632db9c1/preprints/An-irrationality-exponent-bound-for-the-reciprocal-Fibonacci-constant-December-15-2026/paper.pdf) gave the bound $2.761839125$. There we cleared the denominators of one linear form at a time. Here we test a proposed approximation at many even indices of the same interpolation formula. These equations give a nonzero determinant. Prime powers force its absolute norm to grow faster than the two real embeddings allow.

The [arithmetic check](check.py) uses only Python's standard library. [Verification](VERIFY.md) explains how to run it, build the Lean proof, compare the two statements and locate the argument of each section.

[Citation](CITATION.cff) · [Checksums](SHA256SUMS) · [MIT license](LICENSE) · [License for the adapted Cauchy–Binet proof](lean/LICENSE-OAI)
