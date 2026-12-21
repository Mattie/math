module

public import StarPriceMoment

@[expose] public section

set_option autoImplicit false
noncomputable section
open Finset Filter Topology FibonacciMass FibonacciSpacing.Numeric
namespace FibFrame.Gates

def StarWide : Prop := ∀ m : Mode, m.positive = true → m.cutoff ≤ z

def maskedRadial {n : ℕ} (i : RootIndex n) : ℝ :=
  open Classical in if isStar i then 0 else radial i

def mixedMin (n : ℕ) : ℝ :=
  (∑ i ∈ band n true, ∑ k ∈ band n true, min (radial i) (radial k)) -
    (∑ i ∈ band n true, ∑ k ∈ band n true, min (maskedRadial i) (maskedRadial k))

def starBand (n : ℕ) : Finset (RootIndex n) :=
  open Classical in (band n true).filter isStar

def starGridCount (n : ℕ) : ℕ := ⌊((z:ℝ)*n+1)/2⌋₊

def starPairsKernel (n : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ starBand n, min s (radial k)

theorem starPairs_radial_cap (h : StarWide) {n : ℕ} {i : RootIndex n}
    (hi : i ∈ band n true) : radial i ≤ (z:ℝ)*n := by
  have hi' := (mem_filter.mp hi).2
  have hc : (i.1.val.1.cutoff:ℝ) ≤ z := by exact_mod_cast h _ hi'
  exact (radius_cap i.1.property).2.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n))

open Classical in
theorem starPairs_fiber {n : ℕ} (F : ℝ → ℝ) (b : (cells n : Type)) :
    (∑ j : Fiber b.val, if b.val.1.positive = true then
        (if isStar (⟨b,j⟩ : RootIndex n) then F (radius b.val) else 0) else 0) =
      if b.val.1 = .twoPos then F (radius b.val) else 0 := by
  classical
  rcases b with ⟨⟨m,r⟩,hb⟩
  by_cases hm : m = .twoPos
  · subst m
    obtain ⟨j,hj,huniq⟩ := starPoint_unique (mem_cells_real.mp hb).1
    simp only [Mode.positive,ite_true,isStar,coordPoint,true_and]
    rw [sum_eq_single j]
    · rw [ite_eq_left hj]
    · intro k _ hk
      rw [ite_eq_right (fun he => hk (huniq k he))]
    · simp
  · simp [isStar,hm]

theorem starPairs_grid (n : ℕ) (F : ℝ → ℝ) :
    (∑ j ∈ starBand n, F (radial j)) =
      ∑ j ∈ range (starGridCount n), F (2*(j:ℝ)+1) := by
  classical
  unfold starBand band
  rw [sum_filter,sum_filter]
  rw [Fintype.sum_sigma (fun i : RootIndex n =>
    if i.1.val.1.positive = true then (if isStar i then F (radial i) else 0) else 0)]
  change (∑ b : (cells n : Type), ∑ j : Fiber b.val, if b.val.1.positive = true then
    (if isStar (⟨b,j⟩ : RootIndex n) then F (radius b.val) else 0) else 0) = _
  simp_rw [starPairs_fiber]
  change (∑ b ∈ (cells n).attach, if b.val.1 = .twoPos then F (radius b.val) else 0) = _
  rw [sum_attach (cells n) (fun b => if b.1 = .twoPos then F (radius b) else 0),
    sum_cells,sum_eq_single .twoPos]
  · simp only [ite_true]
    symm
    apply Finset.sum_bij (fun j _ => 4*j+2)
    · intro j hj
      have hz : 0 ≤ (z:ℝ) := (cutoff_range Mode.twoPos).1.le
      have hR : (j:ℝ)+1 ≤ ((z:ℝ)*n+1)/2 := by
        have hk : (j+1:ℕ) ≤ starGridCount n := by simpa [Nat.succ_le_iff] using mem_range.mp hj
        simpa using (Nat.le_floor_iff (by positivity : 0 ≤ ((z:ℝ)*n+1)/2)).mp hk
      have hc : (4*j+2:ℕ) ≤ cap n .twoPos := by
        apply (Nat.le_floor_iff (by change 0 ≤ 2*(z:ℝ)*n; positivity)).mpr
        change ((4*j+2:ℕ):ℝ) ≤ 2*(z:ℝ)*n
        push_cast
        linarith
      simp only [radii,mem_filter,mem_range]
      refine ⟨by omega,?_⟩
      exact ⟨by omega,by omega⟩
    · intro j _ k _ he
      omega
    · intro r hr
      obtain ⟨hR,hA⟩ := mem_filter.mp hr
      have hcong : r%4=2 := hA.2
      have hc : (r:ℝ) ≤ 2*(z:ℝ)*n := by
        have hh : r ≤ cap n .twoPos := by have := mem_range.mp hR; omega
        have hz : 0 ≤ (z:ℝ) := (cutoff_range Mode.twoPos).1.le
        exact (Nat.le_floor_iff (by change 0 ≤ 2*(z:ℝ)*n; positivity)).mp hh
      have hr' : r = 4*(r/4)+2 := by omega
      have hj : (r/4:ℕ)+1 ≤ starGridCount n := by
        have hz : 0 ≤ (z:ℝ) := (cutoff_range Mode.twoPos).1.le
        apply (Nat.le_floor_iff (by positivity : 0 ≤ ((z:ℝ)*n+1)/2)).mpr
        push_cast
        have he : (r:ℝ) = 4*((r/4:ℕ):ℝ)+2 := by exact_mod_cast hr'
        linarith
      exact ⟨r/4,mem_range.mpr (by omega),hr'.symm⟩
    · intro j _
      congr 1
      simp only [radius,Mode.slope,Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul]
      ring
  · intro m _ hm
    simp [hm]
  · simp

private theorem starPairs_sum_odds (N : ℕ) :
    (∑ k ∈ range N, (2*(k:ℝ)+1)) = (N:ℝ)^2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

theorem starPairs_kernel (n : ℕ) (s : ℝ) (hs : 0 ≤ s) (hU : s ≤ (z:ℝ)*n) :
    let N := ⌊(s+1)/2⌋₊
    starPairsKernel n s = (starGridCount n:ℝ)*s-s^2/4+((N:ℝ)-s/2)^2 := by
  dsimp only
  let N := ⌊(s+1)/2⌋₊
  let K := starGridCount n
  have hNK : N ≤ K := Nat.floor_mono (by linarith only [hU])
  have hN := Nat.floor_le (show 0 ≤ (s+1)/2 by positivity)
  have hN' := Nat.lt_floor_add_one ((s+1)/2)
  change (N:ℝ) ≤ _ at hN
  change _ < (N:ℝ)+1 at hN'
  unfold starPairsKernel
  rw [starPairs_grid]
  change (∑ j ∈ range K, min s (2*(j:ℝ)+1)) = _
  have hEq : (∑ j ∈ range K, min s (2*(j:ℝ)+1)) =
      (∑ j ∈ range K, s) - ∑ j ∈ range N, (s-(2*(j:ℝ)+1)) := by
    have hz : (∑ j ∈ range K, (s-min s (2*(j:ℝ)+1))) =
        ∑ j ∈ range N, (s-(2*(j:ℝ)+1)) := by
      rw [← Finset.sum_subset (range_mono hNK) (f := fun j : ℕ => s-min s (2*(j:ℝ)+1))]
      · apply Finset.sum_congr rfl
        intro j hj
        have he : (j:ℝ)+1 ≤ N := by exact_mod_cast (Nat.succ_le_iff.mpr (mem_range.mp hj))
        rw [min_eq_right (by linarith only [he,hN])]
      · intro j _ hj
        have he : (N:ℝ) ≤ j := by exact_mod_cast (Nat.le_of_not_gt (fun h => hj (mem_range.mpr h)))
        rw [min_eq_left (by linarith only [he,hN']),sub_self]
    rw [sum_sub_distrib] at hz
    linarith only [hz]
  rw [hEq,sum_sub_distrib,starPairs_sum_odds]
  simp only [Finset.sum_const,card_range,nsmul_eq_mul]
  ring

theorem starPairs_kernel_error (n : ℕ) (s : ℝ) (hs : 0 ≤ s) (hU : s ≤ (z:ℝ)*n) :
    0 ≤ starPairsKernel n s-((starGridCount n:ℝ)*s-s^2/4) ∧
      starPairsKernel n s-((starGridCount n:ℝ)*s-s^2/4) ≤ 1/4 := by
  rw [starPairs_kernel n s hs hU,add_sub_cancel_left]
  have hN := Nat.floor_le (show 0 ≤ (s+1)/2 by positivity)
  have hN' := Nat.lt_floor_add_one ((s+1)/2)
  have ha : 0 ≤ (⌊(s+1)/2⌋₊:ℝ)-s/2+1/2 := by linarith
  have hb : 0 ≤ 1/2-((⌊(s+1)/2⌋₊:ℝ)-s/2) := by linarith
  exact ⟨sq_nonneg _,by nlinarith only [mul_nonneg ha hb]⟩

end FibFrame.Gates
