module

public import ThirdScale
public import ThirdGap
public import ThirdTower
public import ProgressionPoly
public import Progression

@[expose] public section

/-! The location of a first weighted maximum of an integral-root recurrence. -/

open Polynomial

namespace Expo.Third

variable {R K : Type*} [CommRing R] [IsDomain R]
  [NontriviallyNormedField K] [IsUltrametricDist K]

/-- The precision of the recurrence and the digit sum of the distance to
the earliest large coefficient share a common budget. -/
theorem peak {p e n d : ℕ} {ρ : ℝ} (hp : p.Prime) (he : 1 ≤ e) (hr : 0 < ρ)
    (hr1 : ρ < 1) (ι : R →+* K) (hint : ∀ a : R, ‖ι a‖ ≤ 1)
    (u : R) (hu : u ∣ (p : R)) (ht : 0 < ‖ι u‖)
    (heq : ‖ι u‖ ^ e = ρ ^ (p - 1))
    (S l : List R) (hc : ∀ x ∈ l, ∃ a ∈ S, u ∣ x - a)
    (hl : l.length ≤ n) (hnd : n ≤ d)
    (a : ℕ → K) (ha : a d ≠ 0)
    (hrec : Endpoint.Recurs (Recurrence.functional a) ((l.map (fun x => X - C x)).prod.map ι))
    (hpeak : ∀ j < d, ρ ^ ds p j * ‖ι u‖ ^ j * ‖a j‖ < ρ ^ ds p d * ‖ι u‖ ^ d * ‖a d‖) :
    ∃ H W : ℕ, d - n + 1 ≤ H ∧
      (p-1)*(d-n+1) + e*ds p (H-1) + W = (p-1)*e*Nat.clog p d ∧
      (∀ r : ℕ, (H-1) % p^(r+1) ≥ p^r →
        r ≤ ((p+e+1)*(1+S.length*(e+1)*p))*((H-1)%p^r+W+2)^2) := by
  classical
  obtain ⟨i,hi,_,hmax⟩ := Normalize.exists_initial_max ι hint a ⟨d,ha⟩ _
    (Upper.polynomial l).1 (Upper.polynomial l).2 hrec
  have hne : ∃ j, ‖a d‖ ≤ ‖a j‖ := ⟨d, le_rfl⟩
  let m := Nat.find hne
  have hm : ‖a d‖ ≤ ‖a m‖ := Nat.find_spec hne
  have hmin (j : ℕ) (h : ‖a d‖ ≤ ‖a j‖) : m ≤ j := Nat.find_min' hne h
  have hmi := hmin i (hmax d)
  let H := d-m
  let t := d-n+1
  let L := (p-1)*e*Nat.clog p d
  have ht₀ : 0 < t := by unfold t; omega
  have htH : t ≤ H := by unfold t H; omega
  have hcost (j : ℕ) (hj : j < d) (h : ‖a d‖ ≤ ‖a j‖) :
      (p-1)*(d-j) + e*ds p (d-j-1) ≤ L :=
    scale_cost (k:=0) hp he hr hr1 ht heq (norm_pos_iff.mpr ha) hj (by simpa) (hpeak j hj)
  have hH : (p-1)*H + e*ds p (H-1) ≤ L := hcost m (by omega) hm
  have htd := Nat.mul_le_mul_left (p-1) htH
  let W := L-((p-1)*t + e*ds p (H-1))
  have hW : (p-1)*t + e*ds p (H-1) + W = L := Nat.add_sub_of_le (by omega)
  have hHW : H ≤ t+W := by
    have h := Nat.le_mul_of_pos_left (H-t) (Nat.sub_pos_of_lt hp.one_lt)
    rw [Nat.mul_sub] at h;omega
  let w := (e+1)*(W+1)
  have hw : 1 ≤ w := Nat.mul_pos (by omega) (by omega)
  have hs : ∀ j : ℕ, ‖ι u‖ ^ w * ‖a j‖ < ‖a d‖ := by
    suffices h : ‖ι u‖ ^ w * ‖a i‖ < ‖a d‖ from
      fun j => (mul_le_mul_of_nonneg_left (hmax j) (pow_pos ht _).le).trans_lt h
    by_contra! h
    have hle : (p-1)*(d-i+w) + e*ds p (d-i-1) ≤ L :=
      scale_cost hp he hr hr1 ht heq (norm_pos_iff.mpr ha) (by omega) h (hpeak i (by omega))
    exact (precision_cost hp (h:=d-i) (by unfold t;omega) (by unfold H;omega) hW hHW).not_ge hle
  refine ⟨H,W,htH,hW,?_⟩
  apply gap_bound hp he
  intro b
  obtain ⟨P,A,B,hmon,hdeg,hcoeff,hpoly⟩ := progression_poly hp u hu S l hc b w hw
  obtain ⟨j,hj,hjd,hjM,hjA⟩ := progression ι hint l a hrec d (u:=u) (w:=w) (M:=p^b) hs
    P A B hmon hcoeff hpoly
  have hminj := hmin j hjA
  have hHj : d-j ≤ H := by unfold H;omega
  have h1 : H-1+1=H := Nat.sub_add_cancel (by omega)
  refine ⟨d-j,by omega,hjM,?_,?_⟩
  · change H-1+1 ≤ d-j+(W+S.length*w*p^b)
    unfold t at hHW;omega
  · intro h
    have htm := Nat.mul_le_mul_left (p-1) htH
    have hlt := hcost j (by omega) hjA
    rw [h1]
    omega

end Expo.Third
