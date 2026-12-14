module

public import FieldDigits
public import FieldExample
public import FieldWinner
public import Ordinary

@[expose] public section

/-! # Bounding and attaining the fixed-field counts at finite orders -/

namespace Expo.Envelope

open PadicDisk Ball

noncomputable section

variable {p f e : ℕ} [Fact p.Prime]

theorem maximum (E : IntermediateField ℚ_[p] ℂ_[p]) {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest (counts ℂ_[p] (radius p) n (fun x => x ∈ E))
      (sSup (counts ℂ_[p] (radius p) n (fun x => x ∈ E))) := by
  obtain ⟨hr,hr1,hrad⟩ := radius_spec p
  let S := counts ℂ_[p] (radius p) n (fun x => x ∈ E)
  have hbd : BddAbove S := ⟨p ^ (n-2), fun _ h => Upper.unrestricted Fact.out hn hr hr1 hrad h⟩
  have hne : S.Nonempty := by
    obtain ⟨U,d,x,w,h,hx,hA,hw⟩ := (counts_split_two p).1
    refine ⟨1,U,d,x,w,h.trans hn,?_,hA,hw⟩
    intro i hi
    refine ⟨(hx i hi).1,?_⟩
    obtain ⟨a,ha⟩ := (hx i hi).2
    rw [← ha]
    exact E.algebraMap_mem (a : ℚ_[p])
  exact ⟨Nat.sSup_mem hne hbd, fun _ h => le_csSup hbd h⟩

theorem upper (E : IntermediateField ℚ_[p] ℂ_[p]) {n m : ℕ} (hn : 2 ≤ n)
    (he : 1 ≤ e) (hf : 1 ≤ f) (t : ℂ_[p]) (ht : ‖t‖ < 1)
    (hpow : ‖t‖ ^ e = ‖(p : ℂ_[p])‖)
    (hmax : ∀ y : ℂ_[p], y ∈ E → ‖y‖ < 1 → ‖y‖ ≤ ‖t‖)
    (hres : ∀ y : ℂ_[p], y ∈ E → ‖y‖ ≤ 1 → ‖y ^ (p ^ f) - y‖ < 1)
    (h : m ∈ counts ℂ_[p] (radius p) n (fun x => x ∈ E)) :
    m < p ^ f * (n + e * Nat.clog p n - 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hr,hr1,hrad⟩ := radius_spec p
  have ht0 : 0 < ‖t‖ := by
    have hv : 0 < ‖t‖ ^ e := by rw [hpow, ← hrad];exact pow_pos hr _
    exact lt_of_le_of_ne (norm_nonneg _) (by
      intro hh
      rw [← hh,zero_pow (show e ≠ 0 by omega)] at hv
      exact lt_irrefl _ hv)
  refine finite_bound (D := (p-1)*Nat.clog p n) hp hn hr hr1 hrad rfl
    (one_lt_pow₀ hp.one_lt (by omega : f ≠ 0)) ⟨t,ht.le⟩ ?_ ?_ ?_ ?_ h
  · intro y hy
    apply (dvd_iff (norm_pos_iff.mp ht0)).mpr
    exact hmax ((y : ℂ_[p]) ^ (p ^ f) - y)
      (E.sub_mem (E.pow_mem hy (p ^ f)) hy) (hres _ hy (le_one y))
  · exact fun i hi => digits_le hp (hi.trans_le (Nat.le_pow_clog hp.one_lt n))
  · exact Nat.mul_pos he (Nat.clog_pos hp.one_lt hn)
  · change ‖t‖ ^ (e * Nat.clog p n) ≤ _
    rw [pow_mul,hpow,← hrad,← pow_mul]
    exact pow_le_pow_of_le_one hr.le hr1.le (Nat.sub_le _ _)

theorem lower (E : IntermediateField ℚ_[p] ℂ_[p])
    (hf : 1 ≤ f) (t u : ℂ_[p]) (ht : t ∈ E) (ht1 : ‖t‖ < 1)
    (hpow : ‖t‖ ^ e = ‖(p : ℂ_[p])‖) (he : 1 ≤ e)
    (hu : u ∈ E) (hi : ‖u‖ ≤ 1)
    (horb : ∀ i < f-1, ‖u ^ (p ^ (f-1)) - u ^ (p ^ i)‖ = 1)
    (a b : ℕ) (hba : b+2 ≤ a) (hb : e * (a-b-2) ≤ p ^ b) :
    p ^ (a+f) ∈ counts ℂ_[p] (radius p) (p ^ a - e * (a-b-2) + f + 1) (fun x => x ∈ E) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hr,hr1,hrad⟩ := radius_spec p
  have ht0 : 0 < ‖t‖ := by
    have hv : 0 < ‖t‖ ^ e := by rw [hpow, ← hrad]; exact pow_pos hr _
    exact lt_of_le_of_ne (norm_nonneg _) (by
      intro hh
      rw [← hh,zero_pow (show e ≠ 0 by omega)] at hv
      exact lt_irrefl _ hv)
  obtain ⟨U,d,x,w,B,hd,hx,hA,hB,hz,hM⟩ :=
    example_rows p f a (p ^ a - e * (a-b-2)) hf E t u ht ht1 hu hi horb
  have h := peak hp hr hr1 hba hf (fun _ hj h => digits_near hp hba
    ((Nat.sub_le_sub_left hb _).trans hj) h) t ht0 ht1 (hpow.trans hrad.symm) _ B hA hB hz hM
  exact ⟨U,d,x,w,hd,hx,⟨_,h.1⟩,(h.count hp hr hr1 hrad).1⟩

end
end Expo.Envelope
