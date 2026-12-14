module

public import SquareAttained
public import SquareChoices
public import OffsetSize

@[expose] public section

namespace Multiplicity
open Filter
variable {p b e j : ℕ} [hp : Fact p.Prime] {α : ℝ}

theorem square_lower (ha : 0 < α) (hb : b = p^j) (hj : 1 < j) (he : j < e)
    (h₁ : 2 ≤ (j:ℝ)/α) (h₂ : (p:ℝ) ≤ ((e:ℝ)+j-3)/α) (h₃ : (j:ℝ)/α < b)
    (h₄ : ((e:ℝ)+j)/α + ↑(b+(0+1)+1:ℕ) < ↑(p^e+b:ℕ)) :
    ∃ k, IsLeast (attainable p 3 α (p^e+b)) k ∧
      ((e:ℝ)+2*j)/α-b-((p:ℝ)^2+2+3/α) ≤ saving 3 (p^e+b) k := by
  obtain ⟨c,hpc,hc,hc'⟩ := choose_low p h₁
  obtain ⟨D,hD,hd,hd'⟩ := choose_high p h₂
  have hcb : c < b := by exact_mod_cast (hc.trans_lt h₃)
  have hc0 : c ≠ 0 := fun h => hpc (h ▸ dvd_zero _)
  let u := b-c
  have hub : u + c = b := Nat.sub_add_cancel hcb.le
  have hu : ¬p ∣ u := by
    intro h
    apply hpc
    apply (Nat.dvd_add_iff_right h).mpr
    rw [hub, hb]
    exact dvd_pow_self _ (by omega)
  have hu' : (u:ℝ)+c = b := by exact_mod_cast hub
  let d := ⌈(j:ℝ)-α*c⌉₊
  have hcα := (le_div_iff₀ ha).mp hc
  have hd₀ : (j:ℝ)-α*c ≤ d := Nat.le_ceil _
  have hd₁ : (d:ℝ) < (j:ℝ)-α*c+1 := Nat.ceil_lt_add_one (by linarith)
  have hde : (D:ℝ) < ((e:ℝ)+j)/α := hd.trans_lt ((div_lt_div_iff_of_pos_right ha).mpr (by linarith))
  have hdn : D+(b+1+1) < p^e+b := by
    have h' : (D:ℝ) + ↑(b+1+1:ℕ) < ↑(p^e+b:ℕ) := by linarith
    exact_mod_cast h'
  let q := p^e+b-D
  have hq : q+D = p^e+b := Nat.sub_add_cancel (by omega)
  have hq' : (q:ℝ)+D = ↑(p^e+b:ℕ) := by exact_mod_cast hq
  have hat := square_attained hb rfl hj he hu (show u < b by omega) hD hq (by omega)
    (α := α) (d := d) (by linarith [congrArg (fun x : ℝ => α*x) hu'])
    (by linarith [congrArg (fun x : ℝ => α*x) hu'])
    (by linarith [(le_div_iff₀ ha).mp hd])
  obtain ⟨k,hk,_⟩ := minimum_exists p α (show 2 ≤ p^e+b by omega)
  refine ⟨k,hk,?_⟩
  have hk' : (k:ℝ)+3 ≤ (q:ℝ)+u := by
    have := hk.2 hat
    exact_mod_cast (show k+3 ≤ q+u by omega)
  unfold saving
  simp only [Nat.cast_ofNat]
  rw [sub_div,add_div] at hd'
  rw [add_div, mul_div_assoc]
  linarith
end Multiplicity
