# The maximum number of zeros of a $p$-adic exponential polynomial

[Preprint](../../preprints/The-maximum-number-of-zeros-of-a-p-adic-exponential-polynomial-December-14-2026/README.md) · [PDF](../../preprints/The-maximum-number-of-zeros-of-a-p-adic-exponential-polynomial-December-14-2026/paper.pdf) · [Verification](../../preprints/The-maximum-number-of-zeros-of-a-p-adic-exponential-polynomial-December-14-2026/VERIFY.md)

The six theorems below count zeros with analytic multiplicity on the open disk $v_p(x)>1/(p-1)$. All declarations are in `Expo.PadicDisk`. Each statement links to a file that imports only Mathlib. The proof links go to the corresponding declarations in `Solution.lean`.

| Theorem | Statement | Lean proof | Result |
| --- | --- | --- | --- |
| 1.1 | [Statement](expo/Challenge.lean#L36) | [`split_two`](expo/Solution.lean#L36) | The maximum at order two is one. |
| 1.1 | [Statement](expo/Challenge.lean#L19) | [`split_maximum`](expo/Solution.lean#L17) | The triangular-number formula for orders three through $p$. |
| 1.2 | [Statement](expo/Challenge.lean#L52) | [`unrestricted_maximum`](expo/Solution.lean#L54) | The maximum with unrestricted integral frequencies is $p^{n-2}$. |
| 1.2 | [Statement](degree/Challenge.lean#L13) | [`minimum_degree`](degree/Solution.lean#L81) | The least extension degree attaining that maximum. |
| 1.3 | [Statement](envelope/Challenge.lean#L16) | [`fixed_envelope`](envelope/Solution.lean#L26) | The strict upper bound (1.3) and the limsup (1.5). |
| 1.3 | [Statement](third/Challenge.lean#L16) | [`third_term`](third/Solution.lean#L29) | The iterated logarithm bound (1.4) and its matching subsequence. |

## Reading the statements

The definition uses a finite set of points with a natural number at each point bounded by the analytic order of vanishing there. The greatest possible sum of these weights counts all zeros with multiplicity. The nonvanishing condition at some point excludes the zero function.

The minimum-degree theorem gives the least degree. The paper also shows that an unramified extension suffices. In `third_term`, rounding $Z_K(n)/q$ down and $\log_p n$ up costs at most $1+e$ in the error term.

The closed-disk refinements, the algorithm in Section 7 and the sparse polynomial results in Section 8 have proofs in the paper and lie outside these six statements.

## Checking a project

Each of the four directories is a separate Lake project with its own dependency lock. From this directory, choose `expo`, `degree`, `envelope` or `third`. For example, to check the two maxima, run

```sh
cd expo
lake --no-cache build
lake comparator --config comparator.json
```

Use Lean 4.35.0 on Linux with `elan` and `bubblewrap` available. Keep each build in its own directory because the projects share module names. The [verification notes](../../preprints/The-maximum-number-of-zeros-of-a-p-adic-exponential-polynomial-December-14-2026/VERIFY.md) describe the checks on the exported declarations.
