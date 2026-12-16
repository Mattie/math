# The irrationality exponent of the reciprocal Fibonacci constant is less than 2.761839125

The reciprocal Fibonacci constant `ξ = ∑ (1/Fₙ)`, summed from `n = 1`, is irrational and has ordinary irrationality exponent strictly less than `2.761839125`. For every sufficiently large positive integer denominator `q` and every integer numerator `p`, the approximation error is greater than `q⁻²·⁷⁶¹⁸³⁹¹²⁵`.

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean statement](lean/Challenge.lean) · [Lean proof](lean/Solution.lean) · [Verification](VERIFY.md)

The proof interpolates at rational points defined by consecutive Fibonacci numbers. A finite Fibonacci-factorial certificate clears the denominators of the resulting linear forms. The paper includes the certificate and a direct check using exact arithmetic. The bound improves the earlier estimate of 2.8734127396… for the full series. [Matala-aho and Prévost (2002), Theorem 1 and p. 291](https://doi.org/10.1006/jnth.2002.2795)

Build the PDF with `tectonic paper.tex`. Build the Lean proof with `lake build FibonacciBound Solution` from the `lean` directory after retrieving the pinned Mathlib dependencies. See the verification notes for challenge comparison and axiom checks.

