module


@[expose] public section

/-! Every residue congruent to one modulo three is a positive power of
four modulo a prescribed positive power of three. -/
set_option autoImplicit false

namespace Erdos406Runs.FirstZeroLift

private theorem fourMod (n : Nat) : 4^n % 3 = 1 := by
  rw [Nat.pow_mod,show 4%3 = 1 by decide,Nat.one_pow]

/-- A step of size 3^i in the exponent changes just the next digit
modulo 3^(i+2). -/
theorem leadingTerm (i : Nat) : ∃ u, 4^(3^i) = 1 + 3^(i+1)*(1+3*u) := by
  induction i with
  | zero => exact ⟨0,by decide⟩
  | succ i ih =>
    obtain ⟨u,h⟩ := ih
    refine ⟨u + 3^i*(1+3*u)^2 + 3^i*3^i*(1+3*u)^3,?_⟩
    rw [Nat.pow_succ 3 i,Nat.pow_mul,h,Nat.pow_succ 3 (i+1),Nat.pow_succ 3 i]
    grind only

private theorem next (n i : Nat) :
    4^(n+3^i) % (3^(i+1)*3) = (4^n+3^(i+1)) % (3^(i+1)*3) := by
  obtain ⟨u,h⟩ := leadingTerm i
  have e := Nat.mod_add_div (4^n) 3
  rw [fourMod] at e
  have step : 4^n*(1+3^(i+1)*(1+3*u)) =
      4^n+3^(i+1) + 3^(i+1)*3*(4^n/3+4^n*u) := by grind only
  rw [Nat.pow_add,h,step,Nat.add_mul_mod_self_left]

private theorem threeChoices {T x w : Nat} (ht : 0 < T) (low : x%T = w%T) :
    x%(T*3) = w%(T*3) ∨ (x+T)%(T*3) = w%(T*3) ∨ (x+T+T)%(T*3) = w%(T*3) := by
  have add (v : Nat) : (v+T)/T = v/T+1 := by
    simpa using Nat.add_mul_div_left v 1 ht
  have rem (v : Nat) : (v+T)%T = v%T := by
    simp
  simp only [Nat.mod_mul,add,rem,low]
  rcases (show x/T%3 = w/T%3 ∨ (x/T+1)%3 = w/T%3 ∨ (x/T+1+1)%3 = w/T%3 by omega)
    with e|e|e
  · exact .inl (by rw [e])
  · exact .inr (.inl (by rw [e]))
  · exact .inr (.inr (by rw [e]))

private theorem liftSucc {w : Nat} (hw : w%3 = 1) (i : Nat) :
    ∃ n > 0, 4^n % 3^(i+1) = w % 3^(i+1) := by
  induction i with
  | zero => exact ⟨1, by decide, hw.symm⟩
  | succ i ih =>
    obtain ⟨n,hn,prev⟩ := ih
    rw [Nat.pow_succ 3 (i+1)]
    rcases threeChoices (Nat.pow_pos (by decide)) prev with e|e|e
    · exact ⟨n,hn,e⟩
    · exact ⟨n+3^i, by omega, (next n i).trans e⟩
    · refine ⟨n+3^i+3^i,by omega,?_⟩
      rw [next,Nat.add_mod,next,← Nat.add_mod,e]

theorem fourLift {p w : Nat} (hp : 1 ≤ p) (hw : w%3 = 1) :
    ∃ n > 0, 4^n % 3^p = w % 3^p := by
  obtain ⟨i,rfl⟩ : ∃ i, p = i+1 := ⟨p-1,by omega⟩
  exact liftSucc hw i


end Erdos406Runs.FirstZeroLift
