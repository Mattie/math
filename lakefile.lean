import Lake
open Lake DSL
package PeriodCorollaries where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @
  "56a005855ea17e0b0958f73ec801ae140b0a1679"

lean_lib OAI where
  globs := #[.submodules `OAI]
lean_lib PrimeNumberTheoremAnd where
  globs := #[.submodules `PrimeNumberTheoremAnd]
lean_lib Specialization
lean_lib ElementaryPeriods
lean_lib LogRatio
lean_lib PathZeta
lean_lib Zeta
lean_lib CatalanPath
lean_lib CatalanPeriod
lean_lib Challenge
@[default_target]
lean_lib Solution
