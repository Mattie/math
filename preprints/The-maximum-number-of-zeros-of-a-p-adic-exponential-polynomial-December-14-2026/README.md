# The maximum number of zeros of a $p$-adic exponential polynomial

Ryan Matthew Casper · December 14, 2026

How many zeros can an exponential polynomial of order ten have on the disk $v_{11}(x)>1/10$? With frequencies in $\mathbf Z_{11}$ the answer is 33. The function $(\exp x-1-x)^3$ attains it. Allowing integral frequencies in a finite extension raises the maximum to $11^8$.

[Paper (PDF)](paper.pdf) · [LaTeX source](build/main.tex) · [Lean proofs](../../formalizations/Expo/README.md) · [Verification](VERIFY.md) · [Citation](CITATION.cff)

For a prime $p$, write

$$
F(x)=\sum_i P_i(x)\exp(\lambda_i x),\qquad \sum_i(1+\deg P_i)\le n.
$$

The frequencies are distinct and integral, and the nonzero polynomials $P_i$ have coefficients in $\mathbf C_p$. We count zeros in $\mathbf C_p$ with multiplicity on the open disk $v_p(x)>1/(p-1)$.

For frequencies in $\mathbf Z_p$ and $3\le n\le p$, let $T_j=j(j+1)/2$ and choose $b$ so that $T_{b+1}\le n<T_{b+2}$. The maximum is $bp$, with one extra zero when $n=T_{b+2}-1$. At order two the maximum is one.

If the frequencies can lie in any finite extension, the maximum is $p^{n-2}$ for every $n\ge2$. The least extension degree that suffices is $\max(1,n-2)$ for odd $p$ and $\max(1,n-3)$ for $p=2$.

Now fix a finite extension $K$ of ramification index $e$ and residue field size $q$. The maximum satisfies

$$
Z_K(n)\le q\left(n+e\log_p n-\frac{e}{p-1}\log_p^* n\right)+O_K(1).
$$

Infinitely many orders attain this bound to within a bounded error. Here $\log_p^* n$ counts how many times we must take the base-$p$ logarithm to reach a value at most one.

## Reproduction

From this directory run `tectonic --untrusted --outdir . build/main.tex`. Tectonic 0.15.0 produces `main.pdf`. PDF metadata may vary between builds. The [verification notes](VERIFY.md) give the hashes of the distributed files and instructions for checking the six Lean statements.

## Credits and rights

OpenAI Astra agents assisted with the mathematics, Lean formalization, manuscript preparation and review. Gemini assisted with the literature search and manuscript review.

Copyright © 2026 Ryan Matthew Casper. The [MIT license](../../formalizations/Expo/LICENSE) covers the Lean companion. No additional license is granted for the manuscript.
