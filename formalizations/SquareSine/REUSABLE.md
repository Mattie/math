# Results you can use on their own

The expensive part of this proof is producing enough polynomials of bounded degree with prescribed Taylor coefficients at several centers. Four pieces have interfaces that a caller can use independently. The first three belong to OpenAI's π-exponent library. This package supplies a reproducible Lean 4.33.1 port. The fourth records the homogeneous representative needed by the site reduction. After preparing the package, run `lake env lean ReusableExamples.lean` to print the exact types. [Import examples](ReusableExamples.lean) · [Build instructions](VERIFY.md)

## 1. Local Bézout for a regular sequence

Suppose a list of s polynomials in n variables over a field has total degrees at most D, with s ≤ n. Let P be a minimal prime over the ideal they generate. If the list becomes a regular sequence in the localization at P, the quotient of that local ring has module length at most Dˢ. This bounds the multiplicity of a component of an affine intersection. The field need not be algebraically closed. The regular-sequence and minimal-prime hypotheses are where a caller must justify proper intersection locally.

Import `OAI.NumberTheory.PiExponent.LocalAlgebra.AffineLocalRegularBezout` and apply `OAI.PiExponentJets.W22.affine_local_regular_list_bezout`. Its proof homogenizes the sequence, transports regularity and minimality to the cone, applies homogeneous Bézout, and transfers the length bound back. The site uses a separate bounded-degree parameter-selection lemma over an infinite field, then a ramified substitution to obtain the *weighted* bound. A user with an existing regular sequence can start directly at the length theorem. [Parameter selection](site/FILE-GUIDE.md#step-012) · [Local Bézout](site/FILE-GUIDE.md#step-013) · [Length under ramification](site/FILE-GUIDE.md#step-014)

## 2. Ampleness from a uniform margin on curves

Let X be proper over ℂ, H an ample line bundle on X, and L another line bundle. If a single real ε > 0 satisfies ε deg(H|C) ≤ deg(L|C) for every integral curve C in X, then L is ample. Uniformity matters. A proof of positivity separately on each curve does not itself supply ε. The caller chooses H and supplies this inequality. The theorem handles dimension induction, polynomial growth of Euler characteristics, and passage from integral components to X.

Import `OAI.NumberTheory.PiExponent.Ampleness.NumericalAmplenessTheorem` and apply `OAI.PiExponent.NumericalAmpleness.isAmple_of_uniform_curve_margin`. The site proof separates the general criterion (file 030) from constructing the marked model with the required margin (file 268). A different proper complex scheme can use the former and supply its own curve estimates. [Numerical criterion](site/FILE-GUIDE.md#step-030) · [Construction of the margin](site/FILE-GUIDE.md#step-268)

## 3. From an ample twist on a blowup to prescribed jets

Let X be proper over the spectrum of a Noetherian ring, I an ideal sheaf, and A a line bundle. Given ampleness of the particular line bundle `blowupBundle I A` on the blowup, the restriction map `jetRestriction I A n` is surjective for every sufficiently large n. The conclusion concerns all target jets at each such power. It gives no explicit first power. The difficult step is descending sections from the blowup and identifying their images with the ordinary powers of I.

Import `OAI.NumberTheory.PiExponent.Ampleness.BlowupJetSurjectivityComplete` for `OAI.PiExponent.BlowupJetSurjectivity.eventual_blowup_jetRestriction_surjective`. In the logarithmic application, `OAI.NumberTheory.PiExponent.Jets.AdmissibleJetSurjectivity` provides `OAI.PiExponent.AdmissibleJetSurjectivity.eventually_jetRestriction_surjective`, which supplies the ampleness proof for the marked center and hyperplane associated to admissible parameters. This is where the general theorem acquires the arithmetic input. [Use in the square-sine proof](PinnedH1.lean)

## 4. Keeping the homogeneous polynomial after pullback

A section that realizes a jet can still be unusable by a determinant argument if its polynomial degree is lost during restriction. For a monomial projective map over a field, `MO83550PullbackGeometry.pullback_polynomial` identifies the chart coefficient of a pulled-back section with a scalar times a monomial substitution in its original homogeneous polynomial. The input includes a zero exponent, coordinate representatives for the unit vectors, a chart frame, and a polynomial whose dehomogenization agrees with the section. Keeping the scalar allows a caller to change frames.

Import `HomogeneousPullback` for that coefficient identity. Import `JetQuotient` for `MO83550Jet.eventual_homogeneous_quotient`, which applies it to **admissible logarithmic data**, assuming eventual jet-restriction surjectivity. The output is surjectivity onto the polynomial quotient by the nth power of the marked ideal, using homogeneous representatives of degree n. This is the interface between the geometric proof and the determinant proof. [Coefficient identity](HomogeneousPullback.lean) · [Quotient theorem](JetQuotient.lean) · [Construction of the fixed chart](PinnedH1.lean)

The site also isolates two model-specific calculations worth reusing when working with marked curves. File 305 identifies the pole divisor of a coordinate section on the normalized curve. File 320 identifies the zero scheme of the exceptional section with the pulled-back center. Both need the marked-model and chart identifications in their parent statements. The companion pages include those statements in full. [Pole calculation](site/FILE-GUIDE.md#step-305) · [Contact calculation](site/FILE-GUIDE.md#step-320)
