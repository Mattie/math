import Lake
open Lake DSL

package square_sine

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "0df444a360eaa60ab8c11dca51a86af692955474"

lean_lib OAI where
  globs := #[.submodules `OAI]
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib OMAReductions where
  roots := #[`OMAReductions, `OMAStatements]
  globs := #[.submodules `OMAReductions, .submodules `OMAStatements]
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib PinProofs

@[default_target]
lean_lib SquareSine where
  roots := #[`SquareSine, `JetConditionalLimit, `PinnedH1, `PinnedH1Inputs, `HomogeneousPullback, `JetQuotient]
  leanOptions := #[⟨`autoImplicit, false⟩]
