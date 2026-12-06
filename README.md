# The irrationality exponent of π² is less than 4.589897

The principal theorem is `PrimeNumerator.WindowFinal.irrationality_measure_pi_sq`.
Its exact upper bound is the rational number
`821200073639400000000 / 178914706731744129841`. The comparison also covers
finiteness of the exceptional rational approximations and both bounds in Mathlib's
`LiouvilleWith` supremum formulation.

[November 25 preprint, source package, and verification record](https://github.com/Mattie/math/tree/340a6788e1fa269bc760bf4d71867e47897f578b/preprints/The-irrationality-exponent-of-pi-squared-is-less-than-4.589897-November-25-2026)

`Challenge.lean` states the five targets independently using Mathlib.
`Solution.lean` exposes their proofs. The solution starts from the verified
November 25 Lean inputs. The Lake configuration reconstructs the source overlay
inside Lake's scratch directory and checks the original source hashes. The
reconstructed trajectory modules build under `PiSquaredTrajectory` to give
them distinct Lake module paths while preserving their declaration names.
Palomar prepares the dependencies from
`lake-manifest.json` before it loads the Lake configuration. To reproduce the
build outside Palomar on Linux, first fetch the trajectory dependency at its
pinned revision:

```sh
mkdir -p .lake/packages
git clone --no-checkout https://github.com/RamanujanMachine/zeta2_four_trajectory_matrices \
  .lake/packages/Zeta2FourTrajectoryMatrices
git -C .lake/packages/Zeta2FourTrajectoryMatrices checkout --detach a0e8ac417cddc6ffa88e43cfd68d2b58ea339517
lake exe cache get
lake build Solution
```

Ryan Matthew Casper's original code is MIT-licensed. The upstream trajectory
repository by Leibtag, Barkan, Kalisch, Weinbaum, Shalyt, and Kaminer has no
identified code license at the pinned commit. The build reads that external Git
dependency locally. The repository contains the reconstruction recipes from
the original proof package. The PNT+ proof slice under `third-party/pnt/` is
Apache-2.0 and retains the upstream notice in
[`third-party/PNT-PLUS-LICENSE`](third-party/PNT-PLUS-LICENSE).
