# A sharp O(log log m) error term for counting p-adic Wronskian zeros

This is the Lean companion to the two theorems of the paper. The code fixes a prime p and a real α > 0. The Wronskian is counted on the closed disk of radius p^α, and a member of the space has at least m zeros on the closed unit disk. Both counts include multiplicities.

## Check the statements first

[Paper.lean](Paper.lean) imports only Mathlib. It defines analytic convergence, zeros, possible counts, and the two claims. [Audit.lean](Audit.lean) applies the geometric theorems directly to those definitions. Its final commands print the declarations, definitions and axiom dependencies.

* **Theorem 1** is `paper_first`. For fixed n ≥ 2 the saving m − n + 1 − K(m) lies between the maximum score minus a constant and the maximum score plus O(log log m). For each n ≥ 3 a positive multiple of log log m above the maximum score is attained for arbitrarily large m. The score in Lean is already divided by α.
* **Theorem 2** is `paper_second`. In dimension three put b = p^j, e = ⌈2αb⌉ and m = p^e + b. The saving differs from (e + 2j)/α − b by a bounded amount as j tends to infinity.

Both the minimum and the maximum are attained. A finite zero count is expressed by factoring off a nonzero polynomial and leaving a convergent factor that never vanishes on the closed disk. Filtering the polynomial's multiset of roots retains boundary roots and repeated roots. The zero series cannot satisfy this condition.

## Build

Use Elan and the pinned toolchain in [lean/lean-toolchain](lean/lean-toolchain). The project requires Lean 4.34.1 and Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Keep the included Lake manifest. From the extracted directory, in a POSIX shell, run

```sh
cd lean
lake exe cache get
lake build Multiplicity
lake env lean --root=.. -o ../Paper.olean ../Paper.lean
LEAN_PATH="$(cd .. && pwd)" lake env lean ../Audit.lean
```

In PowerShell use the same first four commands, then run

```powershell
$env:LEAN_PATH = (Resolve-Path ..).Path
lake env lean ../Audit.lean
```

The audit prints eight axiom reports. Each should list only `propext`, `Classical.choice` and `Quot.sound`. The build uses individual modules in the project directory. The final proof module is `TheoremTwo`, which imports `TheoremOne`.

## Guide to the proofs

| Part | Files in lean/ |
| --- | --- |
| Taylor weights, last maximizing index, determinant and targets | [Disk](lean/Disk.lean), [Targets](lean/Targets.lean) |
| Polynomial preparation, geometric counts and polynomial reduction | [Prepare](lean/Prepare.lean), [Geometric](lean/Geometric.lean), [Bridge](lean/Bridge.lean), [Truncate](lean/Truncate.lean) |
| Witnesses for the lower bounds and sharpness | [Lower](lean/Lower.lean), [Sharp](lean/Sharp.lean), [Second](lean/Second.lean) |
| Minor estimates and the local estimate | [PolyWr](lean/PolyWr.lean), [Residue](lean/Residue.lean), [LocalEstimate](lean/LocalEstimate.lean) |
| Localization and Theorem 1 | [MinorDecay](lean/MinorDecay.lean), [Located](lean/Located.lean), [Charged](lean/Charged.lean), [TheoremOne](lean/TheoremOne.lean) |
| Choice of radius, rank three and Theorem 2 | [PickRadius](lean/PickRadius.lean), [TripleLower](lean/TripleLower.lean), [SlopeThree](lean/SlopeThree.lean), [TheoremTwo](lean/TheoremTwo.lean) |

The local estimate uses polynomial coefficient extraction after clearing denominators. In dimension three a weighted maximum of coefficient minors selects the radius. These are choices of proof in the formalization. The endpoints quantify over all real α > 0.

The source archive contains no compiled dependencies. The separate manuscript and verification records have their own identities.
