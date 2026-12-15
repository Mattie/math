# The maximum number of zeros of a $p$-adic exponential polynomial

[Preprint](https://github.com/Mattie/math/blob/e5402b5bb84224208157801f88ead8f93c6219ce/preprints/The-maximum-number-of-zeros-of-a-p-adic-exponential-polynomial-December-14-2026/README.md) · [PDF](https://github.com/Mattie/math/blob/e5402b5bb84224208157801f88ead8f93c6219ce/preprints/The-maximum-number-of-zeros-of-a-p-adic-exponential-polynomial-December-14-2026/paper.pdf)

The six theorems below count zeros with analytic multiplicity on the open disk $v_p(x)>1/(p-1)$. All declarations are in `Expo.PadicDisk`. Each statement links to a file that imports only Mathlib. The proof links go to the corresponding declarations in `Solution.lean`.

| Theorem | Statement | Lean proof | Result |
| --- | --- | --- | --- |
| 1.1 | [Statement](Challenge.lean#L40) | [`split_two`](Solution.lean#L54) | The maximum at order two is one. |
| 1.1 | [Statement](Challenge.lean#L23) | [`split_maximum`](Solution.lean#L35) | The triangular-number formula for orders three through $p$. |
| 1.2 | [Statement](Challenge.lean#L56) | [`unrestricted_maximum`](Solution.lean#L72) | The maximum with unrestricted integral frequencies is $p^{n-2}$. |
| 1.2 | [Statement](Challenge.lean#L75) | [`minimum_degree`](Solution.lean#L158) | The least extension degree attaining that maximum. |
| 1.3 | [Statement](Challenge.lean#L97) | [`fixed_envelope`](Solution.lean#L194) | The strict upper bound (1.3) and the limsup (1.5). |
| 1.3 | [Statement](Challenge.lean#L131) | [`third_term`](Solution.lean#L252) | The iterated logarithm bound (1.4) and its matching subsequence. |

## Reading the statements

The definition uses a finite set of points with a natural number at each point bounded by the analytic order of vanishing there. The greatest possible sum of these weights counts all zeros with multiplicity. The nonvanishing condition at some point excludes the zero function.

The minimum-degree theorem gives the least degree. The paper also shows that an unramified extension suffices. In `third_term`, rounding $Z_K(n)/q$ down and $\log_p n$ up costs at most $1+e$ in the error term.

The closed-disk refinements, the algorithm in Section 7 and the sparse polynomial results in Section 8 have proofs in the paper and lie outside these six statements.

## Checking all six theorems

From this directory, use Lean 4.35.0 on Linux with `elan` and `bubblewrap` available.

```sh
lake --no-cache build
lake comparator --config comparator.json
```

The [Comparator configuration](comparator.json) selects all six declarations. [Challenge.lean](Challenge.lean) contains the independent statements with proof placeholders. [Solution.lean](Solution.lean) proves them without importing the Challenge. The [metadata](formalization.yaml) records the source and scope.
