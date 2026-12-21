module

public import SampleEndpoint
public import SampleGateArithmetic
public import GateForm
public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

noncomputable section
namespace FibonacciSample
open Filter Finset Topology FibonacciMass FibonacciPrimary
open FibonacciSpacing.Numeric

def pathStart (r : Row) (m d : ℕ) : ℕ :=
  if r.mode.positive then (otherEnd r m d).toNat else m

def pathFinish (r : Row) (m d : ℕ) : ℕ := pathStart r m d + 2*depth r m d

theorem pathFinish_eq {r : Row} {m d : ℕ} (ho : 0 < otherEnd r m d) :
    pathFinish r m d = if r.mode.positive then m else (otherEnd r m d).toNat := by
  have hc : ((otherEnd r m d).toNat:ℤ) = otherEnd r m d := Int.toNat_of_nonneg ho.le
  unfold pathFinish pathStart
  cases hm : r.mode.positive <;> simp
  · have h : otherEnd r m d = (m:ℤ)+2*(depth r m d:ℤ) := by
      unfold otherEnd orientation
      simp [hm]
    exact_mod_cast (hc.trans h).symm
  · have h : otherEnd r m d = (m:ℤ)-2*(depth r m d:ℤ) := by
      unfold otherEnd orientation
      simp [hm]
    have he : ((otherEnd r m d).toNat:ℤ)+2*(depth r m d:ℤ) = m := by omega
    exact_mod_cast he

theorem pathStart_even {r : Row} {m d : ℕ} (hm : Even m) (ho : 0 < otherEnd r m d) :
    Even (pathStart r m d) := by
  unfold pathStart
  split
  · have he := otherEnd_even (r:=r) (d:=d) hm
    rw [← Int.toNat_of_nonneg ho.le] at he
    exact_mod_cast he
  · exact hm

theorem depth_eq_height {r : Row} {m d : ℕ} (hr : 0 < remainder r m d) :
    depth r m d = rem r m d/(2*r.mode.slope)+2 := by
  have hcast : (remainder r m d:ℝ) = (rem r m d:ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hr.le).symm
  have he : (rem r m d:ℝ)/(r.mode.slope:ℝ)/2 =
      (rem r m d:ℝ)/((2*r.mode.slope:ℕ):ℝ) := by
    push_cast
    field_simp [(slope_pos r).ne']
  unfold depth
  rw [hcast,he,Nat.floor_div_eq_div]

structure PathGeometry (r : Row) (m d : ℕ) : Prop where
  d_pos : 0 < d
  span : 0 < depth r m d
  m_pos : 0 < m
  start_pos : 0 < pathStart r m d
  start_even : Even (pathStart r m d)
  finish_even : Even (pathFinish r m d)
  finish_eq : pathFinish r m d = if r.mode.positive then m else (otherEnd r m d).toNat
  start_lt : (pathStart r m d:ℝ) < crossing r d
  finish_gt : crossing r d < (pathFinish r m d:ℝ)
  startFloor (k : ℕ) (hk : k = 6 ∨ k = 7 ∨ k = 8) :
    ((k*pathStart r m d/d:ℕ):ℤ) = sideFloor r k false
  finishFloor (k : ℕ) (hk : r.mode.guardedGrid k) :
    ((k*pathFinish r m d/d:ℕ):ℤ) = sideFloor r k true
  finishLucas (hm : r.mode = .twoPos) :
    ((7*pathFinish r m d/d:ℕ):ℤ) = sideFloor r 7 true ∨
      ((7*pathFinish r m d/d:ℕ):ℤ) = sideFloor r 7 true+1
  startExtra : ¬d ∣ 8*pathStart r m d+1
  finishExtra : ¬d ∣ 8*pathFinish r m d+1
  noOther (k : ℕ) (j : ℤ) (hk : r.mode.guardedGrid k)
    (hl : (pathStart r m d:ℝ) ≤ (j:ℝ)/(k:ℝ)*(d:ℝ))
    (hu : (j:ℝ)/(k:ℝ)*(d:ℝ) ≤ (pathFinish r m d:ℝ)+2) :
    (j:ℝ)/(k:ℝ) = (r.center:ℝ)

theorem eventual_path_geometry {r : Row} (hr : r.Valid) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℝ, 0 ≤ q → q ≤ 1 → ∀ d ∈ rowRanks r n q, ∀ m : ℕ,
      Even m → sample q = (m:ℝ)/(n:ℝ) → PathGeometry r m d := by
  filter_upwards [eventual_endpoint_floors hr, no_other_grid hr (B:=6) (by norm_num),
    eventually_gt_atTop (0:ℕ)] with n hn hwin hn0 q hq0 hq1 d hd m hm hq
  have hE := hn q hq0 hq1 d hd m hq
  have he := hE.other_pos
  have ha := pathStart_even hm he
  have hb := pathFinish_eq he
  have hpos : (0:ℝ) < n := by exact_mod_cast hn0
  have hmpos : 0 < m := by
    have hh := sample_pos hq0 hq1
    rw [hq] at hh
    have h' := (div_pos_iff.mp hh).elim And.left
      (fun h => (not_lt_of_ge hpos.le h.2).elim)
    exact_mod_cast h'
  have hae : 0 < pathStart r m d := by
    unfold pathStart
    split
    · have hh : (0:ℤ) < ((otherEnd r m d).toNat:ℤ) := by
        rwa [Int.toNat_of_nonneg he.le]
      exact_mod_cast hh
    · exact hmpos
  have hc : ((otherEnd r m d).toNat:ℝ) = (otherEnd r m d:ℝ) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg he.le]
  obtain ⟨hs,hsu⟩ := center_interval hr hq0 hq1 hn0 hq hd
  have hs' := otherEnd_bounds hs.le
  rw [signed_distance] at hs hsu
  refine ⟨rowRanks_pos hr hq0 hq1 hd,by unfold depth; omega,hmpos,hae,ha,?_,hb,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold pathFinish
    exact ha.add (even_two.mul_right _)
  · unfold pathStart
    cases hmode : r.mode.positive
    · have hsign : (r.mode.sign:ℝ) = -1 := by simp [Mode.sign,hmode]
      simp
      rw [hsign] at hs
      linarith
    · have hsign : (r.mode.sign:ℝ) = 1 := by simp [Mode.sign,hmode]
      simp [hc]
      rw [hsign] at hs'
      linarith [hs'.1]
  · rw [hb]
    cases hmode : r.mode.positive
    · have hsign : (r.mode.sign:ℝ) = -1 := by simp [Mode.sign,hmode]
      simp [hc]
      rw [hsign] at hs'
      linarith [hs'.1]
    · have hsign : (r.mode.sign:ℝ) = 1 := by simp [Mode.sign,hmode]
      simp
      rw [hsign] at hs
      linarith
  · intro k hk
    by_cases hcase : k = 7 ∧ r.mode = .twoPos
    · obtain ⟨rfl,hm'⟩ := hcase
      simpa [pathStart,hm',Mode.positive] using hE.otherLucas hm'
    · have hg : r.mode.guardedGrid k := by
        rcases hk with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨rfl,fun h => hcase ⟨rfl,h⟩⟩)
        · exact Or.inr (Or.inr rfl)
      unfold pathStart
      cases hm' : r.mode.positive
      · simpa [hm'] using hE.sampleFloor k hg
      · simpa [hm'] using hE.otherFloor k hg
  · intro k hk
    rw [hb]
    cases hm' : r.mode.positive
    · simpa [hm'] using hE.otherFloor k hk
    · simpa [hm'] using hE.sampleFloor k hk
  · intro hm'
    simpa [hb,hm',Mode.positive] using hE.sampleLucas hm'
  · unfold pathStart
    cases hm' : r.mode.positive
    · simpa [hm'] using hE.sampleExtra
    · simpa [hm'] using hE.otherExtra
  · rw [hb]
    cases hm' : r.mode.positive
    · simpa [hm'] using hE.otherExtra
    · simpa [hm'] using hE.sampleExtra
  · intro k j hk hjl hju
    apply hwin q hq0 hq1 d hd k j hk
    all_goals
      unfold pathStart at hjl
      rw [hb] at hju
      cases hm' : r.mode.positive
      · have hsign : (r.mode.sign:ℝ) = -1 := by simp [Mode.sign,hm']
        simp [hm',hc] at hjl hju
        rw [hsign] at hs hsu hs' ⊢
        linarith [hs'.1,hs'.2]
      · have hsign : (r.mode.sign:ℝ) = 1 := by simp [Mode.sign,hm']
        simp [hm',hc] at hjl hju
        rw [hsign] at hs hsu hs' ⊢
        linarith [hs'.1,hs'.2]

end FibonacciSample
