import Lake
open Lake DSL

package PiSquaredIrrationality

require "leanprover-community" / "mathlib" @ git
  "1f414401f69059aa7eead47b53ee40bd38455eeb"
require Zeta2FourTrajectoryMatrices from git
  "https://github.com/RamanujanMachine/zeta2_four_trajectory_matrices" @
  "a0e8ac417cddc6ffa88e43cfd68d2b58ea339517"

#eval show IO Unit from do
  let generator := __dir__ / "build-proof-sources.py"
  let result ← IO.Process.output { cmd := "python3", args := #["-B", generator.toString] }
  unless result.exitCode == 0 do
    throw <| IO.userError (result.stdout ++ result.stderr)

lean_lib PiSquaredProof where
  srcDir := ".lake/config/palomar-sources"
  roots := #[
    `Bounds, `Chambers, `FiniteRate, `KernelBridge, `KernelChamber, `KernelContent,
    `KernelDigits, `KernelEndToEnd, `KernelFactor, `KernelLocal, `KernelNumerator,
    `KernelReduction, `PrimeNumberTheoremAnd, `PrimeNumeratorPNT, `Rate, `RateBridge,
    `WindowAggregate, `WindowCatalogue, `WindowCriterion, `WindowFinal,
    `WindowGeometry, `WindowPi, `WindowPNT, `Zeta2FourTrajectoryMatrices]

lean_lib Challenge

@[default_target]
lean_lib Solution
