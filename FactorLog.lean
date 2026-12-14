module

public import Radius

@[expose] public section

namespace Multiplicity
open Real
noncomputable def logLoss (n : ℕ) : ℝ := (3*(n:ℝ)+3)*tri (n+2)*4

theorem loss_nonneg (n : ℕ) : 0 ≤ logLoss n := by unfold logLoss; positivity

theorem factor_log {n E : ℕ} (he : 4*(1+2^(n+1))+2 ≤ E) :
    log (factor n (E^3) (2^(n+1)*E^3)) ≤ logLoss n * log E := by
  have he' : 1 ≤ E^3 := one_le_pow₀ (by omega)
  have h : 2*(2*(E^3+2^(n+1)*E^3))+1+1 ≤ E^4 := by
    calc
      _ ≤ (4*(1+2^(n+1))+2)*E^3 := by nlinarith only [he']
      _ ≤ E * E^3 := Nat.mul_le_mul_right _ he
      _ = _ := by ring
  have h' : ((↑(2*(2*(E^3+2^(n+1)*E^3))+1 : ℕ):ℝ)+1) ≤ (E:ℝ)^4 := by exact_mod_cast h
  have hl := log_le_log (by positivity) h'
  rw [log_pow] at hl
  rw [factor,log_pow,penalty,log_pow,logLoss]
  push_cast at *
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl
    (Nat.cast_nonneg (tri (n+2)) : (0:ℝ) ≤ _)) (by positivity : 0 ≤ 3*(n:ℝ)+3)).trans
    (by exact le_of_eq (by ring))

theorem floor_exists (p m D : ℕ) [Fact p.Prime] (hd : D < m) :
    ∃ H, 0 < H ∧ H ≤ m+D ∧ m ≤ H+D ∧ FloorNorm p m D ‖(H:PadicComplex p)‖ := by
  obtain ⟨H,hH,h⟩ := Finset.exists_min_image (Finset.Icc (m-D) (m+D))
    (fun H : ℕ => ‖(H:PadicComplex p)‖) ⟨m,Finset.mem_Icc.mpr (by omega)⟩
  rw [Finset.mem_Icc] at hH
  exact ⟨H,by omega,by omega,by omega,fun t _ _ => h t (Finset.mem_Icc.mpr (by omega))⟩

theorem val_log (p : ℕ) [hp : Fact p.Prime] {H m E : ℕ} (hh : 0 < H)
    (hm : H ≤ m+m) (he : log m ≤ E) (he' : 1 ≤ (E:ℝ)) :
    (padicValNat p H:ℝ)*log p ≤ 2*E := by
  have h0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h : (p:ℝ)^padicValNat p H ≤ 2*m := by
    exact_mod_cast (Nat.le_of_dvd hh (pow_padicValNat_dvd (p := p) (n := H))).trans
      (show H ≤ 2*m by omega)
  have h' := log_le_log (by positivity) h
  rw [log_pow,log_mul (by positivity) hm'.ne'] at h'
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
end Multiplicity
