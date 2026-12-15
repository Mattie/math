module

public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Logic.Function.Iterate

@[expose] public section

/-! Iterated base-p logarithm, counted down to one. -/
namespace Expo.Third

noncomputable def star (p n : ℕ) : ℕ :=
  sInf {i : ℕ | n ≤ (fun x : ℕ => p ^ x)^[i] 1}

end Expo.Third
