module

public import Transfer

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n B m D H : ℕ} [Fact p.Prime] {ε : ℝ}

theorem factor_one (n B D : ℕ) : 1 ≤ factor n B D := one_le_pow₀ (penalty_one _ _)

theorem located (g : Fin (n+1) → (PadicComplex p)[X]) (f : (PadicComplex p)[X])
    (J : Fin (n+1) → ℕ) (hJ : ∀ i, J i ≤ B) (hM : ‖minor g J‖ = 1)
    (hB : 1 ≤ B) (hm : 2^(n+1)*B < m)
    (hg : ∀ i, gn 1 (g i) ≤ 1) (hf : gn 1 f = 1)
    (hH : 0 < H) (h1 : H ≤ m+D) (h2 : m ≤ H+D)
    (hmin : FloorNorm p m (2^(n+1)*B) ‖(H:PadicComplex p)‖)
    (he : 0 ≤ ε) (hε : factor n B D * ε < ‖(H:PadicComplex p)‖)
    (hl : ∀ i j, B < j → ‖(g i).coeff j‖ ≤ ε)
    (hh : ∀ j, j < m-B ∨ m+B < j → ‖f.coeff j‖ ≤ ε) :
    let w := gn 1 (initial (appendCol g f))
    ‖(H:PadicComplex p)‖ ≤ factor n B D * w ∧
      ∃ c : Fin (n+1) → PadicComplex p, (∀ i, ‖c i‖ ≤ 1) ∧
        gn 1 (f-X^H * lin g c) ≤ factor n B D * w := by
  intro w
  let u := fun i => clip 0 B (g i)
  let v := clip (m-B) (m+B) f
  have hp := factor_one n B D
  have he1 : ε < 1 := (le_mul_of_one_le_left he hp).trans_lt
    (hε.trans_le (IsUltrametricDist.norm_natCast_le_one _ _))
  have hv : gn 1 (f-v) ≤ ε := clip_error (by omega) he hh
  have hv1 : gn 1 v = 1 := (close_gn (hv.trans_lt (he1.trans_eq hf.symm))).trans hf
  have hu (i) : gn 1 (u i) ≤ 1 := (clip_norm (Nat.zero_le B) (g i)).trans (hg i)
  have hu' (i) : gn 1 (g i-u i) ≤ ε :=
    clip_error (Nat.zero_le B) he (fun j h => hl i j (by omega))
  have hmu : minor u J = minor g J := by
    unfold minor
    congr 1
    ext i j
    simp [u,clip_coeff (Nat.zero_le B),hJ]
  obtain ⟨ha,c,hc,ht⟩ := local_estimate u v J hJ (by rwa [hmu]) hB hm hu hv1
    (fun i => clip_degree (Nat.zero_le B) _) (clip_window f m B) hH h1 h2 hmin
  have hw : ε < gn 1 (initial (appendCol u v)) :=
    lt_of_mul_lt_mul_left (hε.trans_le ha) (zero_le_one.trans hp)
  have hd := init_append_diff g u f v he hg hu hf.le hv1.le hu' hv
  rw [← neg_sub,gn_neg] at hd
  have eq : w = gn 1 (initial (appendCol u v)) := close_gn (hd.trans_lt hw)
  rw [eq]
  exact ⟨ha,c,hc,transfer_lin g u f v H c he hc hu' hv (hw.le.trans
    (le_mul_of_one_le_left (gn_nonneg one_pos _) hp)) ht⟩
#print axioms located
end Multiplicity
