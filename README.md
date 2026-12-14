# A sharp O(log log m) error term for counting p-adic Wronskian zeros

Ryan Matthew Casper

Suppose a nonzero member of an $n$-dimensional space of analytic functions has at least $m$ zeros on the closed unit disk. How few zeros can the Wronskian have on the closed disk of radius $p^\alpha$, where $\alpha>0$?

Write $K(m)$ for this minimum and $d(m)=m-n+1-K(m)$. The first theorem estimates $d(m)$ by the maximum of $v_p(h)/\alpha-|h-m|$ over positive integers $h$. The lower error is bounded. The upper error is $O(\log\log m)$, and this order is sharp for every fixed $n\ge3$. The second theorem gives a bounded remainder in dimension three on the sequence $m=p^e+p^j$ with $e=\lceil 2\alpha p^j\rceil$.

## Checking the proof

[Challenge.lean](Challenge.lean) states both targets. Its two placeholders belong to the specification. [Solution.lean](Solution.lean) proves them using [Paper.lean](Paper.lean) and [TheoremTwo.lean](TheoremTwo.lean). The polynomial factor in `Paper.zeros` counts roots with multiplicity, including those on the boundary. The remaining analytic factor has no zeros on the disk.

Use the pinned Lean toolchain and Mathlib revision. On Linux with Bubblewrap configured, run

```sh
lake exe cache get
lake build
lake comparator --config comparator-wronskian.json
```

See [formalization.yaml](formalization.yaml) for the correspondence with the paper, authorship and automation. The [MIT license](LICENSE) covers this proof snapshot. The manuscript and separately fetched dependencies retain their own terms.
