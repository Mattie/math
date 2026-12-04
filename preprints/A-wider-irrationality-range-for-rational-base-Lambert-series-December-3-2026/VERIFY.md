# Verification scope

The ordinary proof treats the range $b^{406}<a^{233}$ and both named fractions. The standalone arithmetic certificate checks the strict inequalities used in that proof, including the same-parameter comparison in the unequal-border example. It also checks finite residue profiles at several heights. The paper proves the determinant estimates for arbitrarily large allowed heights. [Paper](paper.pdf) · [Reproduction commands](BUILD.md)

On December 3, 2026 the exact certificate replay passed and Tectonic 0.15.0 built the reviewed nine-page PDF. A cold model review examined the combined proof. A separate check traced the earlier pole formulas and determinant normalization to the pinned source.

The Lean companion proves the main unequal-border theorem and both named corollaries. It checks the signed pole bound, the origin and infinity estimates, real-axis nonvanishing and decay, and the integer-polynomial contradiction. For the cyclotomic degree it uses exact rational panel bounds and totient limits directly on the discrete allowances. [Lean theorem and corollaries](../../formalizations/LambertGap/LambertGap/Irrationality.lean) · [Verification and axiom audit](../../formalizations/LambertGap/VERIFY.md)

The mathematical sources for the comparison are:

- Costa Lambrinoudis, *Nonquadraticity of Lambert Series Values*, accompanying Lean source at `008e3136a95e1e1ea605837ca9742b8613b2034a`. The bordered matrix is in `Lambert/Refinement/Moments.lean`, and the earlier allowances and their transport are in `Lambert/Refinement/Cyclotomic.lean` and `Lambert/Refinement/Transport.lean`.
- caolvchong218, *A bordered determinant for the irrationality of rational-base Lambert series*, December 2, 2026. The version used is `research/erdos1049/BorderedLambert.tex` at `da26c75b1ca684a63c2262bace2aa9045abbbb54`.
