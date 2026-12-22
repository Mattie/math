# The only convergents of π obtained by varying the exponents in Dalzell’s integral are 3 and 22/7

Ryan Matthew Casper · December 21, 2026

[Paper](https://github.com/Mattie/math/blob/d911764451464759b0b40b14b5bab6377892c412/preprints/pi-integral-convergents/paper.pdf) · [Full package](https://github.com/Mattie/math/tree/d911764451464759b0b40b14b5bab6377892c412/preprints/pi-integral-convergents) · [Statements](lean/Challenge.lean) · [Proof](lean/Solution.lean)

For the unweighted numerator xᴬ(1−x)ᴮ and denominator 1+x² with nonnegative integer exponents and constant remainder, only 3 and 22/7 occur as regular continued fraction convergents of π. The square-root denominator √(1−x²) gives none for positive integer exponents. The paper gives full lists at the larger threshold q²|π−p/q| ≤ 1.

For the first family the four fractions at this threshold are 3, 4, 19/6 and 22/7. For the second family the only one is 4.

The [Lean project](lean/lakefile.toml) proves both classifications, the unique minimum at (4,4), the continued fraction assertions and both explicit lower bounds. The proof covers the finite ranges by exact arithmetic. The Python programs in the full package give separate calculations using the arguments in the paper.

From this directory run `cd lean`, `lake exe cache get`, `lake build Solution Challenge` and `lake env lean Verify.lean`. The six placeholders in Challenge are intentional. Solution does not import Challenge.

[MIT license](../../LICENSE)
