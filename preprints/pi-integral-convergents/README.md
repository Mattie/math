# The only convergents of π obtained by varying the exponents in Dalzell’s integral are 3 and 22/7

Ryan Matthew Casper · December 21, 2026

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean proof](lean/Solution.lean) · [Verification](VERIFY.md) · [Citation](CITATION.cff) · [File hashes](SHA256SUMS)

For the unweighted numerator xᴬ(1−x)ᴮ and denominator 1+x² with nonnegative integer exponents and constant remainder, only 3 and 22/7 occur as regular continued fraction convergents of π. The square-root denominator √(1−x²) gives none for positive integer exponents. The paper gives full lists at the larger threshold q²|π−p/q| ≤ 1.

For the first family the four fractions at this threshold are 3, 4, 19/6 and 22/7. For the second family the only one is 4.

The [Lean project](lean/lakefile.toml) proves both classifications, the unique minimum at (4,4), the continued fraction assertions and both explicit lower bounds. The proof covers the finite ranges by exact arithmetic. The programs below give separate calculations using the arguments in the paper.

## Reproduce the finite parts

From this directory, run the two primary checks with Python 3.12 and the standard library. Leave assertions enabled. The recorded runs used Python 3.12.6.

~~~sh
python checks/finite.py
python checks/wallis.py
~~~

* [Section 5](checks/finite.py) uses integer prime weights, a second sieve by exponent and exact rational reduction. Compare the [output](checks/finite.txt) with the six table entries. The first sieve leaves 4,599 degrees. The second leaves 1,037 degrees with 146,388 admissible pairs. The program asserts all six error brackets and the four qualifying rows.
* [Section 6](checks/wallis.py) checks the Wallis recurrence and the endpoint valuations, then tests all 4,851 positive pairs of total degree below 100. Only (1,1) needs the final direct evaluation. The [output](checks/wallis.txt) also includes a separate sample of 4,267 pairs and the weighted example from the introduction.

For a second calculation in a separate Python environment, use the following commands.

~~~sh
python -m pip install gmpy2==2.3.2 sympy==1.14.0
python checks/independent.py
~~~

The [second implementation](checks/independent.py) encloses prime products with directed integer rounding. It certifies 3,995,537 degrees in 812 blocks and checks the remaining 4,462 degrees using the recurrence in Section 5. Its [output](checks/independent.txt) gives the same six enclosures and the same lists. The different rounding and interval tests change the intermediate counts. Both implementations rely on the paper's prime and valuation arguments. The second also checks the square-root family by differencing Wallis moments.

Each saved output includes the script digest. Interpreter versions, line endings and diagnostic formatting can affect the text. Compare the mathematical results and successful exit status.

## Build the paper

Run Tectonic from this directory. The included PDF was built with version 0.15.0.

~~~sh
tectonic paper.tex
~~~

The first build may fetch TeX resources.

## Rights

The manuscript ([PDF](paper.pdf) and [LaTeX](paper.tex)) is © 2026 Ryan Matthew Casper. All rights reserved.

The [MIT license](LICENSE-MIT) covers the original Lean project in `lean/` and the Python verification programs in `checks/`. Third-party dependencies retain their own licenses.
