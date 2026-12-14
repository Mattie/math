# A sharp $O(\log\log m)$ error term for counting $p$-adic Wronskian zeros

Ryan Matthew Casper · December 14, 2026

Rolle’s theorem gives at least $m-1$ zeros of the derivative when a real polynomial has $m$ zeros in an interval. Over $\mathbf C_p$ the shortfall can grow without bound, even when we count derivative zeros on a larger disk.

[Paper (PDF)](paper.pdf) · [LaTeX source](build/main.tex) · [Lean proofs](../../formalizations/WronskianZeros/README.md) · [Verification](VERIFY.md) · [Citation](CITATION.cff)

Fix $n\ge 2$ and $\alpha>0$. Suppose an $n$-dimensional space of analytic functions on the closed disk of radius $p^\alpha$ has a nonzero member with at least $m$ zeros on the closed unit disk. How few zeros can the Wronskian have on the larger disk? Both counts include multiplicities.

Write $K(m)$ for the minimum and $d(m)=m-n+1-K(m)$ for the shortfall. Theorem 1 estimates it using the distance from $m$ to integers divisible by large powers of $p$. Put

$$
S(m)=\max_{h\ge 1,\ h\in\mathbf Z}\left(\frac{v_p(h)}{\alpha}-|h-m|\right).
$$

Then $S(m)-O(1)\le d(m)\le S(m)+O(\log\log m)$. For each fixed $n\ge 3$ the upper error has the right order.

Theorem 2 gives a bounded error on a sequence in dimension three. For example, with $p=2$, $\alpha=3/2$ and $m=2^{3\cdot 2^j}+2^j$, the shortfall is $2^j+4j/3+O(1)$. Lean proves both theorems.

## Reproduction

Run `tectonic --untrusted --outdir . build/main.tex` with Tectonic 0.15.0. The result is named `main.pdf`. Metadata may differ from the distributed PDF. Run `python3 -I check.py` with Python 3.10 or later and assertions enabled to check finite examples of the construction in Section 6.

## Credits and rights

OpenAI Astra agents assisted with mathematical development, Lean formalization, manuscript preparation and review. Gemini Neon, Muse Wonder and Claude Opus assisted with mathematical analysis and review. References appear in the paper.

Copyright © 2026 Ryan Matthew Casper. No additional license is granted for the manuscript or original companion code. Dependencies retain their own licenses.
