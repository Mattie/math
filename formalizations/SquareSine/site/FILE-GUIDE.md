# Reading the 357 site files

Each number identifies one file in parent-first checking order. Follow **Children** to see what proves a reduction, or **Parent** to see who uses a result. A dash in the children column denotes a terminal proof. Each source has a companion page in the archive with its path and the goal from its actual parent. [Download the sources and companion pages](mo-83550.tar.gz).


## The limit and the determinant

| File | What it proves or reduces | Parent | Children |
| --- | --- | --- | --- |
| <a id="step-001"></a>001 | Combines a lower bound on the distance from n/π to the nearest integer with the sine chord inequality. The product is bounded below by a positive multiple of √n. | Catalogue | [002](#step-002), [357](#step-357) |
| <a id="step-002"></a>002 | Transfers the eventual rational approximation bound for π to a uniform nearest-integer bound for n/π. Irrationality controls the finite initial segment. | [001](#step-001) | [003](#step-003), [356](#step-356) |
| <a id="step-003"></a>003 | Rules out arbitrarily good rational approximations of exponent 5/2. A rapidly separated block would force the same truncated logarithm matrix both to have and to lack full row rank. | [002](#step-002) | [004](#step-004), [005](#step-005), [006](#step-006), [355](#step-355) |
| <a id="step-004"></a>004 | Chooses determinant parameters meeting the strict dimension and error inequalities simultaneously. | [003](#step-003) | — |
| <a id="step-005"></a>005 | Extracts a block of exceptional approximants whose logarithmic denominators dominate the product of all earlier scales. | [003](#step-003) | — |
| <a id="step-006"></a>006 | Gets full row rank from interpolation of formal logarithmic jets and a change of coordinates to the truncated logarithm matrix. | [003](#step-003) | [007](#step-007), [354](#step-354) |
| <a id="step-007"></a>007 | Produces bounded-weight interpolating polynomials from homogeneous polynomials on a monomial chart. The pullback preserves the required support bound. | [006](#step-006) | [008](#step-008), [353](#step-353) |
| <a id="step-008"></a>008 | Reduces interpolation at the marked centers to surjectivity modulo a product of jet ideals, ordinary interpolation of finite packets, and invariance under congruence. | [007](#step-007) | [009](#step-009), [351](#step-351), [352](#step-352) |
| <a id="step-009"></a>009 | Chooses the chart and rational cutoff where the homogeneous quotient map is surjective at arbitrarily large scales. Its children supply the local length estimate, the interpolation theorem and the two weight inequalities. | [008](#step-008) | [010](#step-010), [015](#step-015), [349](#step-349), [350](#step-350) |

## Intersection length and the jet ideal

| File | What it proves or reduces | Parent | Children |
| --- | --- | --- | --- |
| <a id="step-010"></a>010 | Bounds the length of an isolated local intersection by the weighted degree budget to the power n divided by the product of the weights. Clearing denominators and making a ramified power substitution reduces it to ordinary local Bézout. | [009](#step-009) | [011](#step-011), [014](#step-014) |
| <a id="step-011"></a>011 | Bounds the local length at the origin by D^n for an ideal generated in degree at most D over an infinite field. It selects regular parameters inside the ideal and passes to the quotient. | [010](#step-010) | [012](#step-012), [013](#step-013) |
| <a id="step-012"></a>012 | Selects n bounded-degree polynomials in the ideal forming a regular sequence after localization and retaining the required minimal prime. | [011](#step-011) | — |
| <a id="step-013"></a>013 | Proves affine local Bézout for a regular list of length s at a minimal prime. Homogenization transfers the problem to the cone and gives the bound D^s. | [011](#step-011) | — |
| <a id="step-014"></a>014 | Computes the effect of substituting xᵢ ↦ aᵢ + xᵢ^wᵢ. The origin remains a minimal component and local quotient length multiplies by the product of the ramification indices. | [010](#step-010) | — |
| <a id="step-015"></a>015 | Lifts weighted representatives modulo the product ideal to homogeneous polynomials in bounded-weight monomials. This supplies eventual surjectivity of the monomial chart map. | [009](#step-009) | [016](#step-016), [348](#step-348) |
| <a id="step-016"></a>016 | Clears the rational weights and converts the integral-weight interpolation estimate back to the original degree budget. | [015](#step-015) | [017](#step-017), [347](#step-347) |
| <a id="step-017"></a>017 | Obtains polynomial representatives with controlled support from a finite family of initial forms, interpolation with bounded overhead, and the strict margin in the weights. | [016](#step-016) | [018](#step-018), [345](#step-345), [346](#step-346) |
| <a id="step-018"></a>018 | Constructs a bounded-degree family whose lowest weight parts have only the origin as common zero at each marked center. It combines the curve inequality with generation along arcs. | [017](#step-017) | [019](#step-019), [023](#step-023) |

## Curve rigidity and the marked model

| File | What it proves or reduces | Parent | Children |
| --- | --- | --- | --- |
| <a id="step-019"></a>019 | Establishes the curve inequality by showing that excess contact forces first the horizontal coordinate and then an ordinary coordinate to be constant. | [018](#step-018) | [020](#step-020), [021](#step-021), [022](#step-022) |
| <a id="step-020"></a>020 | Shows that a curve violating the contact-to-pole inequality has horizontal coordinate identically one. | [019](#step-019) | — |
| <a id="step-021"></a>021 | Uses excess contact in the horizontal fibre to force an ordinary coordinate to lie in the base field. | [019](#step-019) | — |
| <a id="step-022"></a>022 | Proves the required bound in the constant-coordinate case on the fibre, using separation of the center coordinates. | [019](#step-019) | — |
| <a id="step-023"></a>023 | Deduces the initial-form vanishing and common-zero conditions by testing the polynomial family on weighted power-series arcs. | [018](#step-018) | [024](#step-024), [344](#step-344) |
| <a id="step-024"></a>024 | Derives generation on each weighted arc from a universal statement about power-series substitutions and the exact image of the center ideal. | [023](#step-023) | [025](#step-025), [343](#step-343) |
| <a id="step-025"></a>025 | Transfers an identity between products of ideal powers to a generating family after substitution in a power-series domain. | [024](#step-024) | [026](#step-026), [342](#step-342) |
| <a id="step-026"></a>026 | Glues equality of the generated ideal on the affine blowup charts to equality after multiplication by a common power of the center ideal. | [025](#step-025) | [027](#step-027), [341](#step-341) |
| <a id="step-027"></a>027 | Turns a witness at every prime of each standard chart into a finite family with a common exponent and strict degree bound. | [026](#step-026) | [028](#step-028), [340](#step-340) |
| <a id="step-028"></a>028 | Obtains a local witness on each blowup chart by testing maps into local rings where the center ideal has a regular principal generator. | [027](#step-027) | [029](#step-029), [339](#step-339) |
| <a id="step-029"></a>029 | Constructs a bounded-degree polynomial generating the needed ideal power at a chosen probe and lying in that power at every probe. Numerical ampleness and the marked geometric model supply the section. | [028](#step-028) | [030](#step-030), [268](#step-268), [337](#step-337), [338](#step-338) |

## Numerical ampleness

| File | What it proves or reduces | Parent | Children |
| --- | --- | --- | --- |
| <a id="step-030"></a>030 | Proves the numerical ampleness criterion by induction on dimension, using the dimension-zero case, the integral step, and passage from integral components to the whole scheme. | [029](#step-029) | [031](#step-031), [250](#step-250), [266](#step-266), [267](#step-267) |
| <a id="step-031"></a>031 | Proves the integral induction step by finding a slope twist with positive top Euler difference, proving it ample using the criterion on its lower-dimensional restrictions, and descending ampleness to L. | [030](#step-030) | [032](#step-032), [181](#step-181), [235](#step-235), [249](#step-249) |
| <a id="step-032"></a>032 | Finds a rational slope a/b no greater than any ample slope with positive top Euler difference for L^b ⊗ H^a, using the polynomial at the ampleness threshold. | [031](#step-031) | [033](#step-033), [034](#step-034), [138](#step-138), [180](#step-180) |
| <a id="step-033"></a>033 | Defines the nonnegative threshold as the infimum of ample slopes, with L^b ⊗ H^a ample for a/b above it and nonample for a/b below it. | [032](#step-032) | — |
| <a id="step-034"></a>034 | Combines slope calibration, mixed Euler comparison, and the diagonal identity to obtain (a/b + ε)F′(a/b) ≤ (d+1)F(a/b) at ample slopes. | [032](#step-032) | [035](#step-035), [048](#step-048), [122](#step-122), [137](#step-137) |
| <a id="step-035"></a>035 | Uses the vanishing of sufficiently high mixed Euler differences to calibrate a polynomial whose value and derivative give the diagonal and H-direction differences at each slope. | [034](#step-034) | [036](#step-036), [047](#step-047) |
| <a id="step-036"></a>036 | Obtains vanishing of all (d+1)-fold tensor differences of the Euler characteristic in dimension at most d from cohomology finiteness and vanishing above dimension. | [035](#step-035) | [037](#step-037), [043](#step-043), [046](#step-046) |
| <a id="step-037"></a>037 | Reduces finite-dimensionality of line-bundle cohomology in every degree on a proper scheme with an ample line bundle to its projective model. | [036](#step-036) | [038](#step-038), [039](#step-039) |
| <a id="step-038"></a>038 | Constructs a closed immersion over ℂ into projective space from an ample line bundle on a proper scheme, including the empty case. | [037](#step-037) | — |
| <a id="step-039"></a>039 | Proves finite-dimensionality of line-bundle cohomology on a closed subscheme of projective space by combining coordinate twist data, coherent cohomology finiteness, and finite presentation. | [037](#step-037) | [040](#step-040), [041](#step-041), [042](#step-042) |
| <a id="step-040"></a>040 | Supplies projective space with a finite affine cover by coordinate sections, together with the inverse twists and their finite-dimensional cohomology. | [039](#step-039) | — |
| <a id="step-041"></a>041 | Transfers cohomology finiteness from the inverse twists of the ambient coordinate bundle to finitely presented modules on a closed subscheme. | [039](#step-039) | — |
| <a id="step-042"></a>042 | Shows that a module locally isomorphic to the structure sheaf is finitely presented by using its local rank-one frames. | [039](#step-039) | — |
| <a id="step-043"></a>043 | Reduces vanishing of line-bundle cohomology above the dimension bound d to a cover by d+1 affine opens. | [036](#step-036) | [044](#step-044), [045](#step-045) |
| <a id="step-044"></a>044 | Constructs a cover by d+1 affine opens on a proper scheme of dimension at most d using projective affine neighborhoods. | [043](#step-043) | — |
| <a id="step-045"></a>045 | Shows that cohomology of a line bundle vanishes above degree d on a proper scheme covered by d+1 affine opens, using the affine-cover vanishing theorem. | [043](#step-043) | — |
| <a id="step-046"></a>046 | Passes from finite Ext groups and vanishing above dimension d to vanishing of (d+1)-fold mixed tensor differences, allowing the Euler sum to be truncated at any degree at least d. | [036](#step-036) | — |
| <a id="step-047"></a>047 | Builds the slope polynomial from the mixed Euler differences and identifies its derivative with the mixed difference in the H direction. | [035](#step-035) | — |
| <a id="step-048"></a>048 | Lifts the curve-degree margin to the mixed Euler inequality for an ample slope twist by cutting down to dimension one and transferring the differences through each Cartier cut. | [034](#step-034) | [049](#step-049), [082](#step-082), [120](#step-120), [121](#step-121) |
| <a id="step-049"></a>049 | Transfers a degree inequality on integral curves to the Euler-degree inequality on the whole proper one-dimensional scheme by a weighted sum. | [048](#step-048) | [050](#step-050), [081](#step-081) |
| <a id="step-050"></a>050 | Expresses Euler degree on a proper one-dimensional scheme as the sum of degrees on integral curves with their multiplicities, using regular sections of a bundle and its common twist. | [049](#step-049) | [051](#step-051), [066](#step-066), [067](#step-067), [068](#step-068) |
| <a id="step-051"></a>051 | Computes the Euler change from tensoring by a line bundle with a regular section as the multiplicity-weighted sum of its degrees on the integral curves. | [050](#step-050) | [052](#step-052), [063](#step-063), [064](#step-064), [065](#step-065) |
| <a id="step-052"></a>052 | Identifies both the change in Euler characteristic under a regular-section twist and the degree of that twist with the sum of local lengths of its finite zero scheme. | [051](#step-051) | [053](#step-053), [059](#step-059), [062](#step-062) |
| <a id="step-053"></a>053 | Reduces finite-dimensionality of line-bundle cohomology in every degree on a proper scheme with an ample line bundle to its projective model. | [052](#step-052) | [054](#step-054), [055](#step-055) |
| <a id="step-054"></a>054 | Constructs a closed immersion over ℂ into projective space from an ample line bundle on a proper scheme, including the empty case. | [053](#step-053) | — |
| <a id="step-055"></a>055 | Proves finite-dimensionality of line-bundle cohomology on a closed subscheme of projective space by combining coordinate twist data, coherent cohomology finiteness, and finite presentation. | [053](#step-053) | [056](#step-056), [057](#step-057), [058](#step-058) |
| <a id="step-056"></a>056 | Supplies projective space with a finite affine cover by coordinate sections, together with the inverse twists and their finite-dimensional cohomology. | [055](#step-055) | — |
| <a id="step-057"></a>057 | Transfers cohomology finiteness from the inverse twists of the ambient coordinate bundle to finitely presented modules on a closed subscheme. | [055](#step-055) | — |
| <a id="step-058"></a>058 | Shows that a module locally isomorphic to the structure sheaf is finitely presented by using its local rank-one frames. | [055](#step-055) | — |
| <a id="step-059"></a>059 | Reduces vanishing of line-bundle cohomology above the dimension bound d to a cover by d+1 affine opens. | [052](#step-052) | [060](#step-060), [061](#step-061) |
| <a id="step-060"></a>060 | Constructs a cover by d+1 affine opens on a proper scheme of dimension at most d using projective affine neighborhoods. | [059](#step-059) | — |
| <a id="step-061"></a>061 | Shows that cohomology of a line bundle vanishes above degree d on a proper scheme covered by d+1 affine opens, using the affine-cover vanishing theorem. | [059](#step-059) | — |
| <a id="step-062"></a>062 | Uses the Cartier short exact sequence and low-degree cohomology finiteness and vanishing to compute the Euler differences as the sum of local zero-scheme lengths. | [052](#step-052) | — |
| <a id="step-063"></a>063 | Decomposes the length of a regular section’s zero scheme on a proper curve into lengths on integral one-dimensional components weighted by their multiplicities. | [051](#step-051) | — |
| <a id="step-064"></a>064 | Constructs the Γ(X,𝒪_X)-linear structure on sheaf modules by restricting global scalars to each open. | [051](#step-051) | — |
| <a id="step-065"></a>065 | Shows that pullback along a closed immersion preserves line bundles and their ampleness by identifying the pulled-back powers and section opens. | [051](#step-051) | — |
| <a id="step-066"></a>066 | Finds a common twist B such that B and N ⊗ B both have regular sections, by choosing suitable linear combinations from finite generating families. | [050](#step-050) | — |
| <a id="step-067"></a>067 | Uses the tensor unit, symmetry, and associativity to identify the two Euler characteristics needed when comparing N and its common twist. | [050](#step-050) | — |
| <a id="step-068"></a>068 | Derives additivity of degree after restriction to an integral curve from the low-degree cohomology finiteness and vanishing inputs for the curve-degree law. | [050](#step-050) | [069](#step-069), [075](#step-075), [080](#step-080) |
| <a id="step-069"></a>069 | Obtains finite-dimensional H⁰ and H¹ for line bundles on a proper integral curve by embedding it in projective space. | [068](#step-068) | [070](#step-070), [071](#step-071) |
| <a id="step-070"></a>070 | Embeds a proper integral curve with an ample line bundle as a closed subscheme of projective space over ℂ. | [069](#step-069) | — |
| <a id="step-071"></a>071 | Obtains finite-dimensional H⁰ and H¹ for line bundles on a projective model from coordinate twist finiteness and coherent cohomology transfer. | [069](#step-069) | [072](#step-072), [073](#step-073), [074](#step-074) |
| <a id="step-072"></a>072 | Supplies projective space with a finite affine cover by coordinate sections, together with the inverse twists and their finite-dimensional cohomology. | [071](#step-071) | — |
| <a id="step-073"></a>073 | Transfers cohomology finiteness from the inverse twists of the ambient coordinate bundle to finitely presented modules on a closed subscheme. | [071](#step-071) | — |
| <a id="step-074"></a>074 | Shows that a module locally isomorphic to the structure sheaf is finitely presented by using its local rank-one frames. | [071](#step-071) | — |
| <a id="step-075"></a>075 | Proves H² vanishes for line bundles on a proper integral curve with an ample line bundle by producing a two-affine cover. | [068](#step-068) | [076](#step-076), [079](#step-079) |
| <a id="step-076"></a>076 | Gets a two-affine cover of a proper integral curve by first embedding it in projective space. | [075](#step-075) | [077](#step-077), [078](#step-078) |
| <a id="step-077"></a>077 | Embeds a proper integral curve with an ample line bundle as a closed subscheme of projective space over ℂ. | [076](#step-076) | — |
| <a id="step-078"></a>078 | Covers a projectively embedded integral curve by two affine opens by choosing a hyperplane complement that contains the finite part missed by the first affine open. | [076](#step-076) | — |
| <a id="step-079"></a>079 | Uses affine-cover cohomology vanishing to obtain H² = 0 for a line bundle on a proper scheme covered by two affine opens. | [075](#step-075) | — |
| <a id="step-080"></a>080 | Proves the tensor-product degree formula on a closed integral curve using H⁰ and H¹ finiteness and H² vanishing for line bundles on the curve. | [068](#step-068) | — |
| <a id="step-081"></a>081 | Sums the pointwise real inequalities after multiplying each by its nonnegative integer multiplicity. | [049](#step-049) | — |
| <a id="step-082"></a>082 | Constructs a nonempty regular Cartier cut on which both ample bundles remain ample and restriction multiplies the mixed Euler difference by the exponent of the cutting section. | [048](#step-048) | [083](#step-083), [094](#step-094) |
| <a id="step-083"></a>083 | Chooses a regular section of an ample power and packages its nonempty codimension-one zero scheme with the required line-bundle restrictions. | [082](#step-082) | [084](#step-084), [085](#step-085), [093](#step-093) |
| <a id="step-084"></a>084 | Finds a regular section of a positive power of an ample line bundle by taking a suitable linear combination of a finite family of generators. | [083](#step-083) | — |
| <a id="step-085"></a>085 | Constructs the zero scheme of a regular section of an ample power and combines the upper and lower dimension bounds to show it is nonempty of dimension d. | [083](#step-083) | [086](#step-086), [087](#step-087), [088](#step-088) |
| <a id="step-086"></a>086 | Constructs the zero ideal of a section of a line-bundle power, generated on each affine frame by the section’s local coefficient. | [085](#step-085) | — |
| <a id="step-087"></a>087 | Bounds the zero scheme’s dimension by d when the ambient dimension is at most d+1, using that the local section coefficients are non-zero-divisors. | [085](#step-085) | — |
| <a id="step-088"></a>088 | Obtains nonemptiness and dimension at least d for the zero scheme by pulling the section back to an integral closed subscheme of full dimension. | [085](#step-085) | [089](#step-089), [090](#step-090), [091](#step-091), [092](#step-092) |
| <a id="step-089"></a>089 | Finds an integral closed subscheme of the full finite dimension by giving a full-dimensional irreducible closed subset its reduced scheme structure. | [088](#step-088) | — |
| <a id="step-090"></a>090 | Shows that a section of a positive ample power on a positive-dimensional proper integral scheme has a zero, since an everywhere invertible section would make the trivial bundle ample. | [088](#step-088) | — |
| <a id="step-091"></a>091 | Derives dim X ≤ dim Z + 1 for a nonempty section zero scheme on an integral scheme locally of finite type over ℂ, by applying a principal quotient dimension bound at a closed point. | [088](#step-088) | — |
| <a id="step-092"></a>092 | Pulls an ample line bundle and its power section back along a closed immersion and identifies the pulled-back zero support with the inverse image of the original support. | [088](#step-088) | — |
| <a id="step-093"></a>093 | Identifies the pullback of a line bundle along a closed immersion as a line bundle and transfers ampleness via the pulled-back affine section opens. | [083](#step-083) | — |
| <a id="step-094"></a>094 | Derives the mixed Euler difference on a Cartier divisor from the ambient difference by applying a finite-difference identity to the step-n recurrence. | [082](#step-082) | [095](#step-095), [107](#step-107), [119](#step-119) |
| <a id="step-095"></a>095 | Obtains the mixed Euler recurrence for a step of size n by subtracting the Cartier Euler recurrences for powers of M with and without the extra twist N. | [094](#step-094) | [096](#step-096), [102](#step-102), [105](#step-105), [106](#step-106) |
| <a id="step-096"></a>096 | Reduces finite-dimensionality of line-bundle cohomology in every degree on a proper scheme with an ample line bundle to its projective model. | [095](#step-095) | [097](#step-097), [098](#step-098) |
| <a id="step-097"></a>097 | Constructs a closed immersion over ℂ into projective space from an ample line bundle on a proper scheme, including the empty case. | [096](#step-096) | — |
| <a id="step-098"></a>098 | Proves finite-dimensionality of line-bundle cohomology on a closed subscheme of projective space by combining coordinate twist data, coherent cohomology finiteness, and finite presentation. | [096](#step-096) | [099](#step-099), [100](#step-100), [101](#step-101) |
| <a id="step-099"></a>099 | Supplies projective space with a finite affine cover by coordinate sections, together with the inverse twists and their finite-dimensional cohomology. | [098](#step-098) | — |
| <a id="step-100"></a>100 | Transfers cohomology finiteness from the inverse twists of the ambient coordinate bundle to finitely presented modules on a closed subscheme. | [098](#step-098) | — |
| <a id="step-101"></a>101 | Shows that a module locally isomorphic to the structure sheaf is finitely presented by using its local rank-one frames. | [098](#step-098) | — |
| <a id="step-102"></a>102 | Reduces vanishing of line-bundle cohomology above the dimension bound d to a cover by d+1 affine opens. | [095](#step-095) | [103](#step-103), [104](#step-104) |
| <a id="step-103"></a>103 | Constructs a cover by d+1 affine opens on a proper scheme of dimension at most d using projective affine neighborhoods. | [102](#step-102) | — |
| <a id="step-104"></a>104 | Shows that cohomology of a line bundle vanishes above degree d on a proper scheme covered by d+1 affine opens, using the affine-cover vanishing theorem. | [102](#step-102) | — |
| <a id="step-105"></a>105 | Uses the Cartier short exact sequence for a general line-bundle twist to identify the ambient Euler change with the Euler characteristic of the restricted twist. | [095](#step-095) | — |
| <a id="step-106"></a>106 | Supplies the dimension bound and identifies the four ambient twists and their needed restrictions so the Cartier Euler identity applies with and without N. | [095](#step-095) | — |
| <a id="step-107"></a>107 | Specializes mixed-difference vanishing to d copies of M and one copy of N to bound the degree of the mixed Euler sequence. | [094](#step-094) | [108](#step-108), [114](#step-114), [117](#step-117), [118](#step-118) |
| <a id="step-108"></a>108 | Reduces finite-dimensionality of line-bundle cohomology in every degree on a proper scheme with an ample line bundle to its projective model. | [107](#step-107) | [109](#step-109), [110](#step-110) |
| <a id="step-109"></a>109 | Constructs a closed immersion over ℂ into projective space from an ample line bundle on a proper scheme, including the empty case. | [108](#step-108) | — |
| <a id="step-110"></a>110 | Proves finite-dimensionality of line-bundle cohomology on a closed subscheme of projective space by combining coordinate twist data, coherent cohomology finiteness, and finite presentation. | [108](#step-108) | [111](#step-111), [112](#step-112), [113](#step-113) |
| <a id="step-111"></a>111 | Supplies projective space with a finite affine cover by coordinate sections, together with the inverse twists and their finite-dimensional cohomology. | [110](#step-110) | — |
| <a id="step-112"></a>112 | Transfers cohomology finiteness from the inverse twists of the ambient coordinate bundle to finitely presented modules on a closed subscheme. | [110](#step-110) | — |
| <a id="step-113"></a>113 | Shows that a module locally isomorphic to the structure sheaf is finitely presented by using its local rank-one frames. | [110](#step-110) | — |
| <a id="step-114"></a>114 | Reduces vanishing of line-bundle cohomology above the dimension bound d to a cover by d+1 affine opens. | [107](#step-107) | [115](#step-115), [116](#step-116) |
| <a id="step-115"></a>115 | Constructs a cover by d+1 affine opens on a proper scheme of dimension at most d using projective affine neighborhoods. | [114](#step-114) | — |
| <a id="step-116"></a>116 | Shows that cohomology of a line bundle vanishes above degree d on a proper scheme covered by d+1 affine opens, using the affine-cover vanishing theorem. | [114](#step-114) | — |
| <a id="step-117"></a>117 | Passes from finite Ext groups and vanishing above dimension d to vanishing of (d+1)-fold mixed tensor differences, allowing the Euler sum to be truncated at any degree at least d. | [107](#step-107) | — |
| <a id="step-118"></a>118 | Verifies closure under the structure sheaf and tensor product, the tensor unit isomorphism, and associativity for the sheafified tensor product of line bundles. | [107](#step-107) | — |
| <a id="step-119"></a>119 | Bounds the Cartier zero scheme by one dimension less and preserves ampleness of M and local rank one under restriction. | [094](#step-094) | — |
| <a id="step-120"></a>120 | Transfers the curve-degree margin along a closed immersion by composing the curve inclusion and identifying the iterated pullbacks. | [048](#step-048) | — |
| <a id="step-121"></a>121 | Supplies the tensor closure of line bundles, the structure line bundle, and the pointwise Γ(X,𝒪_X)-linear action on sheaf-module morphisms. | [048](#step-048) | — |
| <a id="step-122"></a>122 | Splits the top Euler difference of L^b ⊗ H^a into b times its L-direction mixed difference plus a times its H-direction mixed difference. | [034](#step-034) | [123](#step-123), [134](#step-134), [135](#step-135), [136](#step-136) |
| <a id="step-123"></a>123 | Applies mixed-difference vanishing to d copies of M and the two directions U and V to kill the second tensor difference after d ordinary forward differences. | [122](#step-122) | [124](#step-124), [130](#step-130), [133](#step-133) |
| <a id="step-124"></a>124 | Reduces finite-dimensionality of line-bundle cohomology in every degree on a proper scheme with an ample line bundle to its projective model. | [123](#step-123) | [125](#step-125), [126](#step-126) |
| <a id="step-125"></a>125 | Constructs a closed immersion over ℂ into projective space from an ample line bundle on a proper scheme, including the empty case. | [124](#step-124) | — |
| <a id="step-126"></a>126 | Proves finite-dimensionality of line-bundle cohomology on a closed subscheme of projective space by combining coordinate twist data, coherent cohomology finiteness, and finite presentation. | [124](#step-124) | [127](#step-127), [128](#step-128), [129](#step-129) |
| <a id="step-127"></a>127 | Supplies projective space with a finite affine cover by coordinate sections, together with the inverse twists and their finite-dimensional cohomology. | [126](#step-126) | — |
| <a id="step-128"></a>128 | Transfers cohomology finiteness from the inverse twists of the ambient coordinate bundle to finitely presented modules on a closed subscheme. | [126](#step-126) | — |
| <a id="step-129"></a>129 | Shows that a module locally isomorphic to the structure sheaf is finitely presented by using its local rank-one frames. | [126](#step-126) | — |
| <a id="step-130"></a>130 | Reduces vanishing of line-bundle cohomology above the dimension bound d to a cover by d+1 affine opens. | [123](#step-123) | [131](#step-131), [132](#step-132) |
| <a id="step-131"></a>131 | Constructs a cover by d+1 affine opens on a proper scheme of dimension at most d using projective affine neighborhoods. | [130](#step-130) | — |
| <a id="step-132"></a>132 | Shows that cohomology of a line bundle vanishes above degree d on a proper scheme covered by d+1 affine opens, using the affine-cover vanishing theorem. | [130](#step-130) | — |
| <a id="step-133"></a>133 | Passes from finite Ext groups and vanishing above dimension d to vanishing of (d+1)-fold mixed tensor differences, allowing the Euler sum to be truncated at any degree at least d. | [123](#step-123) | — |
| <a id="step-134"></a>134 | Verifies closure under the structure sheaf and tensor product, the tensor unit isomorphism, and associativity for the sheafified tensor product of line bundles. | [122](#step-122) | — |
| <a id="step-135"></a>135 | Shows that isomorphic sheaf modules have the same truncated Euler characteristic by transporting each Ext group through a ℂ-linear equivalence. | [122](#step-122) | — |
| <a id="step-136"></a>136 | Proves an abstract diagonal identity by using vanishing of the second tensor difference to make the mixed difference additive, then expanding the two powers. | [122](#step-122) | — |
| <a id="step-137"></a>137 | Clears the positive power of b in the value and derivative identities to convert εv ≤ u into the slope polynomial’s differential inequality. | [034](#step-034) | — |
| <a id="step-138"></a>138 | Proves positivity of the top Euler difference of an ample slope twist by induction through regular Cartier cuts, with the structure sheaf as the dimension-zero base. | [032](#step-032) | [139](#step-139), [151](#step-151), [178](#step-178), [179](#step-179) |
| <a id="step-139"></a>139 | Packages a regular positive-power section with its nonempty codimension-one zero scheme, the ample restricted bundle, and the scalar action used to compute its Euler characteristic. | [138](#step-138) | [140](#step-140), [141](#step-141), [149](#step-149), [150](#step-150) |
| <a id="step-140"></a>140 | Finds a regular section of a positive power of an ample line bundle by taking a suitable linear combination of a finite family of generators. | [139](#step-139) | — |
| <a id="step-141"></a>141 | Constructs the zero scheme of a regular section of an ample power and combines the upper and lower dimension bounds to show it is nonempty of dimension d. | [139](#step-139) | [142](#step-142), [143](#step-143), [144](#step-144) |
| <a id="step-142"></a>142 | Constructs the zero ideal of a section of a line-bundle power, generated on each affine frame by the section’s local coefficient. | [141](#step-141) | — |
| <a id="step-143"></a>143 | Bounds the zero scheme’s dimension by d when the ambient dimension is at most d+1, using that the local section coefficients are non-zero-divisors. | [141](#step-141) | — |
| <a id="step-144"></a>144 | Obtains nonemptiness and dimension at least d for the zero scheme by pulling the section back to an integral closed subscheme of full dimension. | [141](#step-141) | [145](#step-145), [146](#step-146), [147](#step-147), [148](#step-148) |
| <a id="step-145"></a>145 | Finds an integral closed subscheme of the full finite dimension by giving a full-dimensional irreducible closed subset its reduced scheme structure. | [144](#step-144) | — |
| <a id="step-146"></a>146 | Shows that a section of a positive ample power on a positive-dimensional proper integral scheme has a zero, since an everywhere invertible section would make the trivial bundle ample. | [144](#step-144) | — |
| <a id="step-147"></a>147 | Derives dim X ≤ dim Z + 1 for a nonempty section zero scheme on an integral scheme locally of finite type over ℂ, by applying a principal quotient dimension bound at a closed point. | [144](#step-144) | — |
| <a id="step-148"></a>148 | Pulls an ample line bundle and its power section back along a closed immersion and identifies the pulled-back zero support with the inverse image of the original support. | [144](#step-144) | — |
| <a id="step-149"></a>149 | Identifies the pullback of a line bundle along a closed immersion as a line bundle and transfers ampleness via the pulled-back affine section opens. | [139](#step-139) | — |
| <a id="step-150"></a>150 | Supplies the linear structure used in the Euler calculation by defining scalar multiplication on sheaf morphisms via restriction to each open. | [139](#step-139) | — |
| <a id="step-151"></a>151 | Shows that cutting by a regular section of M^k multiplies the top Euler difference for M by k, using the Euler recurrence and degree bounds on the two schemes. | [138](#step-138) | [152](#step-152), [165](#step-165), [177](#step-177) |
| <a id="step-152"></a>152 | Gets the two forward-difference degree bounds by applying the ample Hilbert degree bound on the ambient scheme and on its lower-dimensional Cartier restriction. | [151](#step-151) | [153](#step-153), [164](#step-164) |
| <a id="step-153"></a>153 | Reduces vanishing of the (d+1)-st forward difference for powers of an ample bundle to cohomology finiteness and vanishing above dimension d. | [152](#step-152) | [154](#step-154), [160](#step-160), [163](#step-163) |
| <a id="step-154"></a>154 | Reduces finite-dimensionality of line-bundle cohomology in every degree on a proper scheme with an ample line bundle to its projective model. | [153](#step-153) | [155](#step-155), [156](#step-156) |
| <a id="step-155"></a>155 | Constructs a closed immersion over ℂ into projective space from an ample line bundle on a proper scheme, including the empty case. | [154](#step-154) | — |
| <a id="step-156"></a>156 | Proves finite-dimensionality of line-bundle cohomology on a closed subscheme of projective space by combining coordinate twist data, coherent cohomology finiteness, and finite presentation. | [154](#step-154) | [157](#step-157), [158](#step-158), [159](#step-159) |
| <a id="step-157"></a>157 | Supplies projective space with a finite affine cover by coordinate sections, together with the inverse twists and their finite-dimensional cohomology. | [156](#step-156) | — |
| <a id="step-158"></a>158 | Transfers cohomology finiteness from the inverse twists of the ambient coordinate bundle to finitely presented modules on a closed subscheme. | [156](#step-156) | — |
| <a id="step-159"></a>159 | Shows that a module locally isomorphic to the structure sheaf is finitely presented by using its local rank-one frames. | [156](#step-156) | — |
| <a id="step-160"></a>160 | Reduces vanishing of line-bundle cohomology above the dimension bound d to a cover by d+1 affine opens. | [153](#step-153) | [161](#step-161), [162](#step-162) |
| <a id="step-161"></a>161 | Constructs a cover by d+1 affine opens on a proper scheme of dimension at most d using projective affine neighborhoods. | [160](#step-160) | — |
| <a id="step-162"></a>162 | Shows that cohomology of a line bundle vanishes above degree d on a proper scheme covered by d+1 affine opens, using the affine-cover vanishing theorem. | [160](#step-160) | — |
| <a id="step-163"></a>163 | Uses finite Ext ranks and cohomology vanishing above dimension to prove the Euler sequence degree bound for powers of an ample line bundle. | [153](#step-153) | — |
| <a id="step-164"></a>164 | Establishes ampleness and local rank one for the restricted line bundle on the regular zero scheme, together with the bound dim Z ≤ d. | [152](#step-152) | — |
| <a id="step-165"></a>165 | Proves the recurrence f(n+k)−f(n)=g(n+k) for the ambient Euler sequence f and its Cartier restriction g by supplying the geometric and cohomological inputs. | [151](#step-151) | [166](#step-166), [172](#step-172), [175](#step-175), [176](#step-176) |
| <a id="step-166"></a>166 | Reduces finite-dimensionality of line-bundle cohomology in every degree on a proper scheme with an ample line bundle to its projective model. | [165](#step-165) | [167](#step-167), [168](#step-168) |
| <a id="step-167"></a>167 | Constructs a closed immersion over ℂ into projective space from an ample line bundle on a proper scheme, including the empty case. | [166](#step-166) | — |
| <a id="step-168"></a>168 | Proves finite-dimensionality of line-bundle cohomology on a closed subscheme of projective space by combining coordinate twist data, coherent cohomology finiteness, and finite presentation. | [166](#step-166) | [169](#step-169), [170](#step-170), [171](#step-171) |
| <a id="step-169"></a>169 | Supplies projective space with a finite affine cover by coordinate sections, together with the inverse twists and their finite-dimensional cohomology. | [168](#step-168) | — |
| <a id="step-170"></a>170 | Transfers cohomology finiteness from the inverse twists of the ambient coordinate bundle to finitely presented modules on a closed subscheme. | [168](#step-168) | — |
| <a id="step-171"></a>171 | Shows that a module locally isomorphic to the structure sheaf is finitely presented by using its local rank-one frames. | [168](#step-168) | — |
| <a id="step-172"></a>172 | Reduces vanishing of line-bundle cohomology above the dimension bound d to a cover by d+1 affine opens. | [165](#step-165) | [173](#step-173), [174](#step-174) |
| <a id="step-173"></a>173 | Constructs a cover by d+1 affine opens on a proper scheme of dimension at most d using projective affine neighborhoods. | [172](#step-172) | — |
| <a id="step-174"></a>174 | Shows that cohomology of a line bundle vanishes above degree d on a proper scheme covered by d+1 affine opens, using the affine-cover vanishing theorem. | [172](#step-172) | — |
| <a id="step-175"></a>175 | Applies Euler additivity to the Cartier sequence for M^n and M^(n+k), identifying its quotient with the restricted power of exponent n+k. | [165](#step-165) | — |
| <a id="step-176"></a>176 | Supplies ampleness and the dimension bound on the Cartier restriction and verifies that every power on the ambient and restricted schemes is a line bundle. | [165](#step-165) | — |
| <a id="step-177"></a>177 | From a step-k recurrence and the degree bounds on f and g, telescopes the constant top differences to get k Δ^(d+1)f(0)=Δ^d g(0). | [151](#step-151) | — |
| <a id="step-178"></a>178 | Shows χ(𝒪_X)>0 on a nonempty proper zero-dimensional scheme by identifying degree-zero Ext with the finite-dimensional algebra of global functions. | [138](#step-138) | — |
| <a id="step-179"></a>179 | Checks that every slope twist L^b ⊗ H^a is a line bundle by building local frames for tensor products and powers. | [138](#step-138) | — |
| <a id="step-180"></a>180 | Makes F(t)/(t+ε)^d nonincreasing via the derivative inequality, then uses positivity at the threshold and rational density to find a nonnegative rational slope at or below it. | [032](#step-032) | — |
| <a id="step-181"></a>181 | Proves ampleness from the curve-degree margin and positive top Euler difference, assuming ampleness on lower-dimensional closed subschemes. | [031](#step-031) | [182](#step-182), [196](#step-196), [217](#step-217) |
| <a id="step-182"></a>182 | Deduces that the Euler sequence of L tends to +∞ from its forward-difference degree bound and positive top difference. | [181](#step-181) | [183](#step-183), [195](#step-195) |
| <a id="step-183"></a>183 | Bounds the degree of the Euler sequence of powers of L, which need not be ample, by repeating L in the mixed-difference vanishing theorem on a scheme with ample H. | [182](#step-182) | [184](#step-184), [190](#step-190), [193](#step-193), [194](#step-194) |
| <a id="step-184"></a>184 | Reduces finite-dimensionality of line-bundle cohomology in every degree on a proper scheme with an ample line bundle to its projective model. | [183](#step-183) | [185](#step-185), [186](#step-186) |
| <a id="step-185"></a>185 | Constructs a closed immersion over ℂ into projective space from an ample line bundle on a proper scheme, including the empty case. | [184](#step-184) | — |
| <a id="step-186"></a>186 | Proves finite-dimensionality of line-bundle cohomology on a closed subscheme of projective space by combining coordinate twist data, coherent cohomology finiteness, and finite presentation. | [184](#step-184) | [187](#step-187), [188](#step-188), [189](#step-189) |
| <a id="step-187"></a>187 | Supplies projective space with a finite affine cover by coordinate sections, together with the inverse twists and their finite-dimensional cohomology. | [186](#step-186) | — |
| <a id="step-188"></a>188 | Transfers cohomology finiteness from the inverse twists of the ambient coordinate bundle to finitely presented modules on a closed subscheme. | [186](#step-186) | — |
| <a id="step-189"></a>189 | Shows that a module locally isomorphic to the structure sheaf is finitely presented by using its local rank-one frames. | [186](#step-186) | — |
| <a id="step-190"></a>190 | Reduces vanishing of line-bundle cohomology above the dimension bound d to a cover by d+1 affine opens. | [183](#step-183) | [191](#step-191), [192](#step-192) |
| <a id="step-191"></a>191 | Constructs a cover by d+1 affine opens on a proper scheme of dimension at most d using projective affine neighborhoods. | [190](#step-190) | — |
| <a id="step-192"></a>192 | Shows that cohomology of a line bundle vanishes above degree d on a proper scheme covered by d+1 affine opens, using the affine-cover vanishing theorem. | [190](#step-190) | — |
| <a id="step-193"></a>193 | Passes from finite Ext groups and vanishing above dimension d to vanishing of (d+1)-fold mixed tensor differences, allowing the Euler sum to be truncated at any degree at least d. | [183](#step-183) | — |
| <a id="step-194"></a>194 | Verifies closure under the structure sheaf and tensor product, the tensor unit isomorphism, and associativity for the sheafified tensor product of line bundles. | [183](#step-183) | — |
| <a id="step-195"></a>195 | Expands the integer sequence in the Newton binomial basis and uses its positive leading coefficient to show that it tends to +∞. | [182](#step-182) | — |
| <a id="step-196"></a>196 | Obtains a finite section cover from an Euler sequence tending to +∞ by first finding a nonzero section of a positive power and then extending the cover across its zero scheme. | [181](#step-181) | [197](#step-197), [204](#step-204) |
| <a id="step-197"></a>197 | Extracts a nonzero section of a positive power of L from Euler growth and eventual constancy of the higher cohomology ranks. | [196](#step-196) | [198](#step-198), [203](#step-203) |
| <a id="step-198"></a>198 | Reduces eventual constancy of cohomology ranks in degrees 2 through dim X to Serre vanishing for ample twists of finitely presented modules, applied on the zero schemes of two regular sections. | [197](#step-197) | [199](#step-199), [202](#step-202) |
| <a id="step-199"></a>199 | Derives Serre vanishing for sufficiently high ample twists of a finitely presented module using an acyclic ambient projective model. | [198](#step-198) | [200](#step-200), [201](#step-201) |
| <a id="step-200"></a>200 | Embeds the scheme in projective space so that a positive power of its ample bundle is the restriction of the coordinate line bundle, whose nonnegative powers have no positive cohomology. | [199](#step-199) | — |
| <a id="step-201"></a>201 | Transfers Serre vanishing from the ambient coordinate cover and acyclic powers to all sufficiently high ample twists of a finitely presented module on the closed subscheme. | [199](#step-199) | — |
| <a id="step-202"></a>202 | Uses regular sections of B and L ⊗ B and Serre vanishing on their zero schemes to make the cohomology ranks of powers of L eventually constant in degrees at least two up to dim X. | [198](#step-198) | — |
| <a id="step-203"></a>203 | With the higher ranks eventually constant, a large Euler characteristic forces positive rank in degree zero and hence a nonzero section at some positive index. | [197](#step-197) | — |
| <a id="step-204"></a>204 | Builds a finite cover by sections of one positive power of L from a nonzero section and sections that cover its zero scheme. | [196](#step-196) | [205](#step-205), [216](#step-216) |
| <a id="step-205"></a>205 | Reduces finding sections of L^(ab) through every point of the zero scheme of a nonzero section of L^a to cohomological lifting. | [204](#step-204) | [206](#step-206), [209](#step-209), [215](#step-215) |
| <a id="step-206"></a>206 | Proves eventual H¹ vanishing for powers of an ample line bundle by combining the projective ambient model with the vanishing transfer. | [205](#step-205) | [207](#step-207), [208](#step-208) |
| <a id="step-207"></a>207 | Embeds the scheme in projective space so that a positive power of its ample bundle is the restriction of the coordinate line bundle, whose nonnegative powers have no positive cohomology. | [206](#step-206) | — |
| <a id="step-208"></a>208 | Specializes the vanishing transfer from the ambient model to H¹ of sufficiently high powers of the ample bundle. | [206](#step-206) | — |
| <a id="step-209"></a>209 | Gets finite-dimensional H¹ for each line bundle on the integral ambient scheme by passing to a projective model. | [205](#step-205) | [210](#step-210), [211](#step-211) |
| <a id="step-210"></a>210 | Constructs a projective embedding over ℂ for a proper integral scheme with an ample line bundle, in any dimension. | [209](#step-209) | — |
| <a id="step-211"></a>211 | Obtains finite-dimensional H⁰ and H¹ for line bundles on a projective model from coordinate twist finiteness and coherent cohomology transfer. | [209](#step-209) | [212](#step-212), [213](#step-213), [214](#step-214) |
| <a id="step-212"></a>212 | Supplies projective space with a finite affine cover by coordinate sections, together with the inverse twists and their finite-dimensional cohomology. | [211](#step-211) | — |
| <a id="step-213"></a>213 | Transfers cohomology finiteness from the inverse twists of the ambient coordinate bundle to finitely presented modules on a closed subscheme. | [211](#step-211) | — |
| <a id="step-214"></a>214 | Shows that a module locally isomorphic to the structure sheaf is finitely presented by using its local rank-one frames. | [211](#step-211) | — |
| <a id="step-215"></a>215 | Uses cohomology finiteness and Serre vanishing on the Cartier zero scheme of a nonzero section to lift sections of a common positive power through every point of that zero scheme. | [205](#step-205) | — |
| <a id="step-216"></a>216 | Uses the b-th power of the given section away from its zeros and the supplied sections over its zeros, then takes a finite subcover by compactness. | [204](#step-204) | — |
| <a id="step-217"></a>217 | Turns a finite section cover of a positive power into ampleness by deriving positive degree on every integral curve from the given margin. | [181](#step-181) | [218](#step-218), [234](#step-234) |
| <a id="step-218"></a>218 | Shows every positive power of L has positive degree on each closed integral curve, using the positive degree of the ample reference bundle and the degree formula for powers. | [217](#step-217) | [219](#step-219), [220](#step-220), [221](#step-221), [233](#step-233) |
| <a id="step-219"></a>219 | Shows an ample bundle on a proper integral curve has positive Euler degree by taking a regular section of a positive power with a nonempty zero scheme. | [218](#step-218) | — |
| <a id="step-220"></a>220 | Shows the Euler degree of the n-th power of a line bundle on an integral curve is n times its degree, using the curve cohomology bounds. | [218](#step-218) | — |
| <a id="step-221"></a>221 | Packages H⁰ and H¹ finiteness together with H² vanishing for line bundles on a proper integral curve with an ample bundle. | [218](#step-218) | [222](#step-222), [228](#step-228) |
| <a id="step-222"></a>222 | Obtains finite-dimensional H⁰ and H¹ for line bundles on a proper integral curve by embedding it in projective space. | [221](#step-221) | [223](#step-223), [224](#step-224) |
| <a id="step-223"></a>223 | Embeds a proper integral curve with an ample line bundle as a closed subscheme of projective space over ℂ. | [222](#step-222) | — |
| <a id="step-224"></a>224 | Obtains finite-dimensional H⁰ and H¹ for line bundles on a projective model from coordinate twist finiteness and coherent cohomology transfer. | [222](#step-222) | [225](#step-225), [226](#step-226), [227](#step-227) |
| <a id="step-225"></a>225 | Supplies projective space with a finite affine cover by coordinate sections, together with the inverse twists and their finite-dimensional cohomology. | [224](#step-224) | — |
| <a id="step-226"></a>226 | Transfers cohomology finiteness from the inverse twists of the ambient coordinate bundle to finitely presented modules on a closed subscheme. | [224](#step-224) | — |
| <a id="step-227"></a>227 | Shows that a module locally isomorphic to the structure sheaf is finitely presented by using its local rank-one frames. | [224](#step-224) | — |
| <a id="step-228"></a>228 | Proves H² vanishes for line bundles on a proper integral curve with an ample line bundle by producing a two-affine cover. | [221](#step-221) | [229](#step-229), [232](#step-232) |
| <a id="step-229"></a>229 | Gets a two-affine cover of a proper integral curve by first embedding it in projective space. | [228](#step-228) | [230](#step-230), [231](#step-231) |
| <a id="step-230"></a>230 | Embeds a proper integral curve with an ample line bundle as a closed subscheme of projective space over ℂ. | [229](#step-229) | — |
| <a id="step-231"></a>231 | Covers a projectively embedded integral curve by two affine opens by choosing a hyperplane complement that contains the finite part missed by the first affine open. | [229](#step-229) | — |
| <a id="step-232"></a>232 | Uses affine-cover cohomology vanishing to obtain H² = 0 for a line bundle on a proper scheme covered by two affine opens. | [228](#step-228) | — |
| <a id="step-233"></a>233 | Checks that restriction along a closed immersion preserves both line bundles and ampleness of H, and commutes with each power of L. | [218](#step-218) | — |
| <a id="step-234"></a>234 | Shows the projective morphism from a section cover is finite because a contracted integral curve would have degree zero, and concludes ampleness of L. | [217](#step-217) | — |
| <a id="step-235"></a>235 | Transforms the degree margin ε into bε+a for L^b ⊗ H^a and passes that margin and the ample reference bundle to closed subschemes. | [031](#step-031) | [236](#step-236), [237](#step-237), [238](#step-238), [244](#step-244) |
| <a id="step-236"></a>236 | Constructs the slope twist as a line bundle and proves that closed restriction preserves its inherited degree margin by composing the curve inclusion. | [235](#step-235) | — |
| <a id="step-237"></a>237 | Computes the degree of the slope twist on each integral curve as b deg L + a deg H by the curve tensor and power laws. | [235](#step-235) | — |
| <a id="step-238"></a>238 | Obtains finite-dimensional H⁰ and H¹ for line bundles on a proper integral curve by embedding it in projective space. | [235](#step-235) | [239](#step-239), [240](#step-240) |
| <a id="step-239"></a>239 | Embeds a proper integral curve with an ample line bundle as a closed subscheme of projective space over ℂ. | [238](#step-238) | — |
| <a id="step-240"></a>240 | Obtains finite-dimensional H⁰ and H¹ for line bundles on a projective model from coordinate twist finiteness and coherent cohomology transfer. | [238](#step-238) | [241](#step-241), [242](#step-242), [243](#step-243) |
| <a id="step-241"></a>241 | Supplies projective space with a finite affine cover by coordinate sections, together with the inverse twists and their finite-dimensional cohomology. | [240](#step-240) | — |
| <a id="step-242"></a>242 | Transfers cohomology finiteness from the inverse twists of the ambient coordinate bundle to finitely presented modules on a closed subscheme. | [240](#step-240) | — |
| <a id="step-243"></a>243 | Shows that a module locally isomorphic to the structure sheaf is finitely presented by using its local rank-one frames. | [240](#step-240) | — |
| <a id="step-244"></a>244 | Proves H² vanishes for line bundles on a proper integral curve with an ample line bundle by producing a two-affine cover. | [235](#step-235) | [245](#step-245), [248](#step-248) |
| <a id="step-245"></a>245 | Gets a two-affine cover of a proper integral curve by first embedding it in projective space. | [244](#step-244) | [246](#step-246), [247](#step-247) |
| <a id="step-246"></a>246 | Embeds a proper integral curve with an ample line bundle as a closed subscheme of projective space over ℂ. | [245](#step-245) | — |
| <a id="step-247"></a>247 | Covers a projectively embedded integral curve by two affine opens by choosing a hyperplane complement that contains the finite part missed by the first affine open. | [245](#step-245) | — |
| <a id="step-248"></a>248 | Uses affine-cover cohomology vanishing to obtain H² = 0 for a line bundle on a proper scheme covered by two affine opens. | [244](#step-244) | — |
| <a id="step-249"></a>249 | Shows a least ample rational slope must be zero, since every positive ample slope admits a smaller one, then descends ampleness from L^b to L. | [031](#step-031) | — |
| <a id="step-250"></a>250 | Passes the dimension-bounded numerical criterion from integral schemes to all schemes by applying it on integral closed subschemes and identifying degrees under iterated pullback. | [030](#step-030) | [251](#step-251), [265](#step-265) |
| <a id="step-251"></a>251 | Deduces ampleness on the whole proper scheme from ampleness on its integral closed subschemes by taking the finite cover by integral components. | [250](#step-250) | [252](#step-252), [264](#step-264) |
| <a id="step-252"></a>252 | Passes to the reduction, restricts the finite closed cover and its ample bundles to it, and lifts ampleness from the reduction to the original scheme. | [251](#step-251) | [253](#step-253), [258](#step-258), [263](#step-263) |
| <a id="step-253"></a>253 | Reduces ampleness descent from a full-support closed subscheme to Serre vanishing and the corresponding section-lifting argument. | [252](#step-252) | [254](#step-254), [257](#step-257) |
| <a id="step-254"></a>254 | Derives Serre vanishing for sufficiently high ample twists of a finitely presented module using an acyclic ambient projective model. | [253](#step-253) | [255](#step-255), [256](#step-256) |
| <a id="step-255"></a>255 | Embeds the scheme in projective space so that a positive power of its ample bundle is the restriction of the coordinate line bundle, whose nonnegative powers have no positive cohomology. | [254](#step-254) | — |
| <a id="step-256"></a>256 | Transfers Serre vanishing from the ambient coordinate cover and acyclic powers to all sufficiently high ample twists of a finitely presented module on the closed subscheme. | [254](#step-254) | — |
| <a id="step-257"></a>257 | Uses Serre vanishing to lift high-power sections from a full-support closed subscheme and transfers affineness across the thickening. | [253](#step-253) | — |
| <a id="step-258"></a>258 | Reduces ampleness on a reduced proper scheme covered by finitely many closed subschemes to the Serre vanishing input for gluing. | [252](#step-252) | [259](#step-259), [262](#step-262) |
| <a id="step-259"></a>259 | Derives Serre vanishing for sufficiently high ample twists of a finitely presented module using an acyclic ambient projective model. | [258](#step-258) | [260](#step-260), [261](#step-261) |
| <a id="step-260"></a>260 | Embeds the scheme in projective space so that a positive power of its ample bundle is the restriction of the coordinate line bundle, whose nonnegative powers have no positive cohomology. | [259](#step-259) | — |
| <a id="step-261"></a>261 | Transfers Serre vanishing from the ambient coordinate cover and acyclic powers to all sufficiently high ample twists of a finitely presented module on the closed subscheme. | [259](#step-259) | — |
| <a id="step-262"></a>262 | Uses Serre vanishing on the closed pieces to lift sections through the complementary ideals and prove ampleness on a reduced scheme from a finite closed cover. | [258](#step-258) | — |
| <a id="step-263"></a>263 | Uses closed base change to transfer ampleness on an ideal’s closed subscheme to the closed subscheme defined by its pullback ideal. | [252](#step-252) | — |
| <a id="step-264"></a>264 | Covers a Noetherian scheme by finitely many integral closed subschemes by endowing each irreducible component with its reduced scheme structure. | [251](#step-251) | — |
| <a id="step-265"></a>265 | Shows that restriction to a closed subscheme preserves local rank one and preserves ampleness by pulling back power sections. | [250](#step-250) | — |
| <a id="step-266"></a>266 | Proves every line bundle on a proper zero-dimensional scheme is ample using frames over the affine one-point opens. | [030](#step-030) | — |
| <a id="step-267"></a>267 | Bounds the Krull dimension by taking the maximum of finite-type dimension bounds over a finite affine cover. | [030](#step-030) | — |

## The proper model and its two curve degrees

| File | What it proves or reduces | Parent | Children |
| --- | --- | --- | --- |
| <a id="step-268"></a>268 | Builds the proper marked model and a uniform positive margin between the two curve degrees. This supplies the specific geometric data to which the numerical ampleness criterion applies. | [029](#step-029) | [269](#step-269), [270](#step-270), [274](#step-274), [324](#step-324) |
| <a id="step-269"></a>269 | Constructs the blowup with its universal mapping property, line bundles and an ample comparison twist on the same model. | [268](#step-268) | — |
| <a id="step-270"></a>270 | Obtains a polynomial from a section on the common model, combining a coefficient-support bound, a section generating at the selected probe and descent along the projection. | [268](#step-268) | [271](#step-271), [272](#step-272), [273](#step-273) |
| <a id="step-271"></a>271 | Bounds every monomial in the affine coefficient of a global section of a power by its weighted pole budget. | [270](#step-270) | — |
| <a id="step-272"></a>272 | Chooses a section whose chart coefficient generates the required power at the chosen principal probe and lies in that power at every principal probe. | [270](#step-270) | — |
| <a id="step-273"></a>273 | Proves that the structure-sheaf unit into its pushforward along the marked blowup projection is an isomorphism. | [270](#step-270) | — |
| <a id="step-274"></a>274 | Proves the signed curve-degree inequality by separating contracted or boundary curves from curves meeting the marked affine chart. | [268](#step-268) | [275](#step-275), [293](#step-293), [294](#step-294), [307](#step-307) |
| <a id="step-275"></a>275 | Proves nonnegative degrees for both restricted bundles on contracted curves and on curves avoiding the chart, using covers by generating sections. | [274](#step-274) | [276](#step-276), [292](#step-292) |
| <a id="step-276"></a>276 | Shows that a line bundle covered by nonvanishing loci of sections on a proper integral complex curve has nonnegative Euler degree. | [275](#step-275) | [277](#step-277), [278](#step-278), [291](#step-291) |
| <a id="step-277"></a>277 | Proves that a globally generated line bundle on the specified proper integral curve is trivial or ample, using the morphism defined by its generating sections. | [276](#step-276) | — |
| <a id="step-278"></a>278 | Establishes the required Euler-degree bound for an ample bundle by supplying low-degree finiteness, higher vanishing and the numerical conclusion under these hypotheses. | [276](#step-276) | [279](#step-279), [285](#step-285), [290](#step-290) |
| <a id="step-279"></a>279 | Obtains finite-dimensional H⁰ and H¹ for line bundles on a proper integral curve by embedding it in projective space. | [278](#step-278) | [280](#step-280), [281](#step-281) |
| <a id="step-280"></a>280 | Embeds a proper integral curve with an ample line bundle as a closed subscheme of projective space over ℂ. | [279](#step-279) | — |
| <a id="step-281"></a>281 | Obtains finite-dimensional H⁰ and H¹ for line bundles on a projective model from coordinate twist finiteness and coherent cohomology transfer. | [279](#step-279) | [282](#step-282), [283](#step-283), [284](#step-284) |
| <a id="step-282"></a>282 | Supplies projective space with a finite affine cover by coordinate sections, together with the inverse twists and their finite-dimensional cohomology. | [281](#step-281) | — |
| <a id="step-283"></a>283 | Transfers cohomology finiteness from the inverse twists of the ambient coordinate bundle to finitely presented modules on a closed subscheme. | [281](#step-281) | — |
| <a id="step-284"></a>284 | Shows that a module locally isomorphic to the structure sheaf is finitely presented by using its local rank-one frames. | [281](#step-281) | — |
| <a id="step-285"></a>285 | Proves H² vanishes for line bundles on a proper integral curve with an ample line bundle by producing a two-affine cover. | [278](#step-278) | [286](#step-286), [289](#step-289) |
| <a id="step-286"></a>286 | Gets a two-affine cover of a proper integral curve by first embedding it in projective space. | [285](#step-285) | [287](#step-287), [288](#step-288) |
| <a id="step-287"></a>287 | Embeds a proper integral curve with an ample line bundle as a closed subscheme of projective space over ℂ. | [286](#step-286) | — |
| <a id="step-288"></a>288 | Covers a projectively embedded integral curve by two affine opens by choosing a hyperplane complement that contains the finite part missed by the first affine open. | [286](#step-286) | — |
| <a id="step-289"></a>289 | Uses affine-cover cohomology vanishing to obtain H² = 0 for a line bundle on a proper scheme covered by two affine opens. | [285](#step-285) | — |
| <a id="step-290"></a>290 | Deduces nonnegative Euler degree for the ample line bundle under the stated cohomological finiteness and vanishing bounds. | [278](#step-278) | — |
| <a id="step-291"></a>291 | Identifies the chosen Euler-degree readout with the intrinsic cohomology expression so that the nonnegativity estimate applies. | [276](#step-276) | — |
| <a id="step-292"></a>292 | Constructs covers by nonvanishing sections for the two restricted bundles in the contracted and boundary cases. | [275](#step-275) | — |
| <a id="step-293"></a>293 | Represents the generic point of a curve meeting the affine chart by function-field coordinates of transcendence degree one, with some element of the center ideal nonzero. | [274](#step-274) | — |
| <a id="step-294"></a>294 | Computes the degree of the pulled-back polarizing bundle from the weighted coordinate poles, using normalization and the pole formula on the normal curve. | [274](#step-274) | [295](#step-295), [298](#step-298) |
| <a id="step-295"></a>295 | Transfers the degree computation to a finite normal model that is an isomorphism on a dense open. Euler-degree invariance applies to the two line bundles. | [294](#step-294) | [296](#step-296), [297](#step-297) |
| <a id="step-296"></a>296 | Constructs the finite normalization with the specified function field, integrally closed stalks and the finiteness needed for Euler degree. | [295](#step-295) | — |
| <a id="step-297"></a>297 | Shows that Euler degree of the restricted line bundles is preserved by the stated finite modification, using exact sequences and finite-dimensional cohomology. | [295](#step-295) | — |
| <a id="step-298"></a>298 | Identifies the degree on the normalized curve by comparing the divisor of a section with the maximum pole order of its monomial coordinates. | [294](#step-294) | [299](#step-299), [306](#step-306) |
| <a id="step-299"></a>299 | Computes the Euler degree as the sum of pole multiplicities from local lengths of a Cartier zero scheme and the curve cohomology bounds. | [298](#step-298) | [300](#step-300), [301](#step-301), [305](#step-305) |
| <a id="step-300"></a>300 | Expresses the Euler characteristic difference for a Cartier inclusion as a finite sum of lengths at its zero scheme under the stated cohomological hypotheses. | [299](#step-299) | — |
| <a id="step-301"></a>301 | Supplies finite-dimensional cohomology in degrees zero and one and vanishing in degree two on the normal model via a finite pencil and a two-affine cover. | [299](#step-299) | [302](#step-302), [303](#step-303), [304](#step-304) |
| <a id="step-302"></a>302 | Builds a finite morphism to the projective parameter line together with a cover of the curve by two affine opens. | [301](#step-301) | — |
| <a id="step-303"></a>303 | Uses the finite pencil to establish finite-dimensional cohomology in degrees zero and one for line bundles, with compatible complex scalar action. | [301](#step-301) | — |
| <a id="step-304"></a>304 | Uses the two-affine cover to prove vanishing of second cohomology of a line bundle on the proper curve. | [301](#step-301) | — |
| <a id="step-305"></a>305 | Constructs the pole divisor of a marked coordinate section. Its coefficients realize the extremal coordinate valuations and their sum equals the zero-scheme length. | [299](#step-299) | — |
| <a id="step-306"></a>306 | Computes the sum of pole multiplicities by optimizing over the weighted monomials at each valuation. | [298](#step-298) | — |
| <a id="step-307"></a>307 | Computes the exceptional bundle degree as the negative of the sum of positive contact orders, by passing to the normalization and reading local lengths. | [274](#step-274) | [308](#step-308), [311](#step-311) |
| <a id="step-308"></a>308 | Transfers the degree computation to a finite normal model that is an isomorphism on a dense open. Euler-degree invariance applies to the two line bundles. | [307](#step-307) | [309](#step-309), [310](#step-310) |
| <a id="step-309"></a>309 | Constructs the finite normalization with the specified function field, integrally closed stalks and the finiteness needed for Euler degree. | [308](#step-308) | — |
| <a id="step-310"></a>310 | Shows that Euler degree of the restricted line bundles is preserved by the stated finite modification, using exact sequences and finite-dimensional cohomology. | [308](#step-308) | — |
| <a id="step-311"></a>311 | On the normal model, converts the local length of the center ideal at each relevant valuation into an order bound for every nonzero evaluated generator. | [307](#step-307) | [312](#step-312), [323](#step-323) |
| <a id="step-312"></a>312 | Realizes the finite contact divisor by maps from valuation rings and identifies its multiplicities with the lengths of the corresponding affine ideal quotients. | [311](#step-311) | [313](#step-313), [322](#step-322) |
| <a id="step-313"></a>313 | Identifies contact lengths on the pulled-back center with valuation-ring quotient lengths at their centers. | [312](#step-312) | [314](#step-314), [321](#step-321) |
| <a id="step-314"></a>314 | Expresses the exceptional degree as the negative sum of positive local lengths using the Cartier inclusion and the curve cohomology bounds. | [313](#step-313) | [315](#step-315), [316](#step-316), [320](#step-320) |
| <a id="step-315"></a>315 | Expresses the Euler characteristic difference for a Cartier inclusion as a finite sum of lengths at its zero scheme under the stated cohomological hypotheses. | [314](#step-314) | — |
| <a id="step-316"></a>316 | Supplies finite-dimensional cohomology in degrees zero and one and vanishing in degree two on the normal model via a finite pencil and a two-affine cover. | [314](#step-314) | [317](#step-317), [318](#step-318), [319](#step-319) |
| <a id="step-317"></a>317 | Builds a finite morphism to the projective parameter line together with a cover of the curve by two affine opens. | [316](#step-316) | — |
| <a id="step-318"></a>318 | Uses the finite pencil to establish finite-dimensional cohomology in degrees zero and one for line bundles, with compatible complex scalar action. | [316](#step-316) | — |
| <a id="step-319"></a>319 | Uses the two-affine cover to prove vanishing of second cohomology of a line bundle on the proper curve. | [316](#step-316) | — |
| <a id="step-320"></a>320 | Constructs the Cartier inclusion for the pulled-back exceptional bundle on the marked normal curve and proves positivity of its local lengths. | [314](#step-314) | — |
| <a id="step-321"></a>321 | Identifies local contact lengths with quotient lengths in valuation rings by comparing the stalks at their centers. | [313](#step-313) | — |
| <a id="step-322"></a>322 | Extends the finite center ideal across its chart, proving that its support stays in the chart and its restriction recovers the original ideal. | [312](#step-312) | — |
| <a id="step-323"></a>323 | Bounds each local quotient length by the valuation of every nonzero image from the ideal and checks coordinate orders are nonnegative. | [311](#step-311) | — |
| <a id="step-324"></a>324 | Establishes additivity of curve degree for the two tensor-power combinations needed to turn the signed bound into a uniform curve margin. | [268](#step-268) | [325](#step-325), [331](#step-331), [336](#step-336) |
| <a id="step-325"></a>325 | Obtains finite-dimensional H⁰ and H¹ for line bundles on a proper integral curve by embedding it in projective space. | [324](#step-324) | [326](#step-326), [327](#step-327) |
| <a id="step-326"></a>326 | Embeds a proper integral curve with an ample line bundle as a closed subscheme of projective space over ℂ. | [325](#step-325) | — |
| <a id="step-327"></a>327 | Obtains finite-dimensional H⁰ and H¹ for line bundles on a projective model from coordinate twist finiteness and coherent cohomology transfer. | [325](#step-325) | [328](#step-328), [329](#step-329), [330](#step-330) |
| <a id="step-328"></a>328 | Supplies projective space with a finite affine cover by coordinate sections, together with the inverse twists and their finite-dimensional cohomology. | [327](#step-327) | — |
| <a id="step-329"></a>329 | Transfers cohomology finiteness from the inverse twists of the ambient coordinate bundle to finitely presented modules on a closed subscheme. | [327](#step-327) | — |
| <a id="step-330"></a>330 | Shows that a module locally isomorphic to the structure sheaf is finitely presented by using its local rank-one frames. | [327](#step-327) | — |
| <a id="step-331"></a>331 | Proves H² vanishes for line bundles on a proper integral curve with an ample line bundle by producing a two-affine cover. | [324](#step-324) | [332](#step-332), [335](#step-335) |
| <a id="step-332"></a>332 | Gets a two-affine cover of a proper integral curve by first embedding it in projective space. | [331](#step-331) | [333](#step-333), [334](#step-334) |
| <a id="step-333"></a>333 | Embeds a proper integral curve with an ample line bundle as a closed subscheme of projective space over ℂ. | [332](#step-332) | — |
| <a id="step-334"></a>334 | Covers a projectively embedded integral curve by two affine opens by choosing a hyperplane complement that contains the finite part missed by the first affine open. | [332](#step-332) | — |
| <a id="step-335"></a>335 | Uses affine-cover cohomology vanishing to obtain H² = 0 for a line bundle on a proper scheme covered by two affine opens. | [331](#step-331) | — |
| <a id="step-336"></a>336 | Applies tensor-product and tensor-power degree identities to the particular bundles used for the marked-model comparison. | [324](#step-324) | — |

## From local generators to interpolation

| File | What it proves or reduces | Parent | Children |
| --- | --- | --- | --- |
| <a id="step-337"></a>337 | Chooses common positive integral powers of the weights and proves finiteness of the zero set of the product of the powered center ideals. | [029](#step-029) | — |
| <a id="step-338"></a>338 | Localizes a positive order bound for the product ideal at one marked center and derives the order bound for each nonzero powered generator there. | [029](#step-029) | — |
| <a id="step-339"></a>339 | Converts the universal principal-probe statement to a pointwise witness nonvanishing at a specified prime of a standard chart. | [028](#step-028) | — |
| <a id="step-340"></a>340 | Puts the pointwise witnesses at chart primes into one bounded-weight family and verifies equality after localization. | [027](#step-027) | — |
| <a id="step-341"></a>341 | Derives the global ideal identity after multiplying by a common power, using equality at all primes of the standard charts. | [026](#step-026) | — |
| <a id="step-342"></a>342 | Cancels the nonzero principal image of an ideal in a domain after mapping an identity of ideal powers. | [025](#step-025) | — |
| <a id="step-343"></a>343 | Computes the image of the product center ideal on a nonzero weighted arc as the principal ideal generated by the prescribed power of the series variable. | [024](#step-024) | — |
| <a id="step-344"></a>344 | Reads the first weighted homogeneous components from arc coefficients. Generation of the same series ideal on every nonzero arc forces their common zero locus to be the origin. | [023](#step-023) | — |
| <a id="step-345"></a>345 | Constructs interpolation packets of controlled weight from finite colength of the initial-form ideal, with a fixed additive degree cost. | [017](#step-017) | — |
| <a id="step-346"></a>346 | Converts packet matching with a strict weight margin into eventual representatives of every class modulo the product ideal power. | [017](#step-017) | — |
| <a id="step-347"></a>347 | Clears positive rational weights to a common positive integer by multiplying each by a positive integer. | [016](#step-016) | — |
| <a id="step-348"></a>348 | Packs monomials under a scaled weighted simplex into homogeneous products of bounded-weight monomials and extends the lift linearly. | [015](#step-015) | — |
| <a id="step-349"></a>349 | Verifies the volume and individual-coordinate inequalities for the chosen numerical weights. | [009](#step-009) | — |
| <a id="step-350"></a>350 | Proves separation of same-cardinality weight products using the imposed growth of the logarithmic denominators. | [009](#step-009) | — |
| <a id="step-351"></a>351 | Prescribes finitely many formal jet coefficients simultaneously at distinct centers using coprime ideals and the Chinese remainder theorem. | [008](#step-008) | — |
| <a id="step-352"></a>352 | Proves that congruence modulo the product ideal power preserves every jet coefficient below the weighted cutoff. | [008](#step-008) | — |
| <a id="step-353"></a>353 | Shows that a homogeneous polynomial pulled back by bounded-weight monomials has every support exponent within the scaled budget, including after scalar multiplication. | [007](#step-007) | — |
| <a id="step-354"></a>354 | Transfers surjectivity of formal logarithmic interpolation to row independence of the matrix with truncated logarithms. | [006](#step-006) | — |

## Analytic rank loss and the sine bound

| File | What it proves or reduces | Parent | Children |
| --- | --- | --- | --- |
| <a id="step-355"></a>355 | Proves eventual rank loss for the explicit determinant matrix under the exceptional approximation inequalities, contradicting geometric full rank. | [003](#step-003) | — |
| <a id="step-356"></a>356 | Uses irrationality of π to bound all nearest-integer distances away from zero on each finite positive initial segment. | [002](#step-002) | — |
| <a id="step-357"></a>357 | Proves the real sine chord bound by reducing to the interval around the nearest integer. | [001](#step-001) | — |
