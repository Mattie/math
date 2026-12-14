module

public import ClearPower

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {i j : ℕ}

theorem peak_diff (g f : (PadicComplex p)[X]) (hg : Last (g:PowerSeries (PadicComplex p)) 1 i)
    (hf : Last (f:PowerSeries (PadicComplex p)) 1 j) (hij : i < j) :
    gn 1 g * gn 1 f * ‖((j-i:ℕ):PadicComplex p)‖ ≤ gn 1 (pairW g f) := by
  have hd : 0 < ‖((j-i:ℕ):PadicComplex p)‖ :=
    norm_pos_iff.mpr (by exact_mod_cast (show j-i ≠ 0 by omega))
  obtain ⟨N,hN⟩ := tiny_nat p hd
  have hn : ‖((N+2:ℕ):PadicComplex p) * i‖ < ‖((j-i:ℕ):PadicComplex p)‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans_lt hN
  have h := clear_lower N hg hf
  have he : (N+1)*i+j = (N+2)*i+(j-i) := by rw [show N+2 = (N+1)+1 by omega,add_mul (N+1) 1 i,one_mul];omega
  rw [he,Nat.cast_add,Nat.cast_mul,dom_add hn] at h
  have h1 : 0 < gn 1 g := gn_pos one_pos (by intro h; have := hg.pos; simp [h,weight] at this)
  have h2 : 0 < gn 1 f := gn_pos one_pos (by intro h; have := hf.pos; simp [h,weight] at this)
  apply (le_max_iff.mp h).resolve_right
  rw [mul_comm ‖((N+2:ℕ):PadicComplex p)‖]
  exact (mul_lt_mul_of_pos_left hN (mul_pos h1 h2)).not_ge

#print axioms peak_diff
end Multiplicity
