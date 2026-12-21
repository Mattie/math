module

public import StarPrice
public import RadiusMoments

@[expose] public section

open Finset Filter Topology FibonacciMass
open FibonacciSpacing.Numeric

namespace FibFrame.Gates

theorem starPrice_fiber {n : ℕ} (b : (cells n : Type)) :
    (∑ j : Fiber b.val, if b.val.1.positive = true then starPrice (⟨b,j⟩ : RootIndex n) else 0) =
      if b.val.1 = .twoPos then 389*(radius b.val)^2/4 else 0 := by
  classical
  rcases b with ⟨⟨m,r⟩,hb⟩
  by_cases hm : m = .twoPos
  · subst m
    obtain ⟨j,hj,huniq⟩ := starPoint_unique (mem_cells_real.mp hb).1
    have he (k : Fiber (.twoPos,r)) :
        starPrice (⟨⟨(.twoPos,r),hb⟩,k⟩ : RootIndex n) =
          if point (.twoPos,r) k = starPoint r then 389*(radius (.twoPos,r))^2/4 else 0 := by
      simp [starPrice,isStar,coordPoint,radial]
    simp only [Mode.positive,ite_true,he]
    rw [sum_eq_single j]
    · rw [ite_eq_left hj]
    · intro k _ hk
      rw [ite_eq_right (fun h => hk (huniq k h))]
    · simp
  · simp [starPrice,isStar,hm]

theorem starPrice_sum (n : ℕ) :
    (∑ i ∈ band n true, starPrice i) =
      (389/8:ℝ)*(prefixMoment .twoPos (cap n .twoPos) 2/(Mode.twoPos.slope:ℝ)^2) := by
  classical
  unfold band
  rw [sum_filter,Fintype.sum_sigma' (fun b : (cells n : Type) => fun j : Fiber b.val =>
    if b.val.1.positive = true then starPrice (⟨b,j⟩ : RootIndex n) else 0)]
  simp_rw [starPrice_fiber]
  change (∑ b ∈ (cells n).attach, if b.val.1 = .twoPos then 389*(radius b.val)^2/4 else 0) = _
  rw [sum_attach (cells n) (fun b => if b.1 = .twoPos then 389*(radius b)^2/4 else 0),
    sum_cells,sum_eq_single .twoPos]
  · simp only [ite_true]
    rw [radii,sum_filter,prefixMoment_cells]
    simp only [div_eq_mul_inv,sum_mul,mul_sum]
    apply sum_congr rfl
    intro r _
    by_cases hr : allowed .twoPos r
    · have hd : degree .twoPos r = 2 := by simp [degree,step,divisor,cut,split,Mode.slope]
      simp only [hr,ite_true,rowWeight,hd,radius,Mode.slope,Nat.cast_ofNat]
      ring
    · simp [hr,rowWeight]
  · intro m _ hm
    simp [hm]
  · simp

theorem starPrice_limit :
    Tendsto (fun n => (∑ i ∈ band n true, starPrice i)/(n:ℝ)^3) atTop
      (𝓝 ((389/24:ℝ)*(z:ℝ)^3)) := by
  have h := (mode_moment_lim .twoPos (k := 2) (by decide)).const_mul (389/8:ℝ)
  simp only [modeDensity,Mode.cutoff] at h
  convert h using 1
  · funext n
    rw [starPrice_sum,mul_div_assoc]
  · congr 1
    ring

noncomputable def starMoment {n : ℕ} (k : ℕ) (i : RootIndex n) : ℝ :=
  open Classical in if isStar i then (radial i)^k else 0

theorem starMoment_fiber {n : ℕ} (k : ℕ) (b : (cells n : Type)) :
    (∑ j : Fiber b.val, if b.val.1.positive = true then starMoment k (⟨b,j⟩ : RootIndex n) else 0) =
      if b.val.1 = .twoPos then (radius b.val)^k else 0 := by
  classical
  rcases b with ⟨⟨m,r⟩,hb⟩
  by_cases hm : m = .twoPos
  · subst m
    obtain ⟨j,hj,huniq⟩ := starPoint_unique (mem_cells_real.mp hb).1
    have he (j' : Fiber (.twoPos,r)) :
        starMoment k (⟨⟨(.twoPos,r),hb⟩,j'⟩ : RootIndex n) =
          if point (.twoPos,r) j' = starPoint r then (radius (.twoPos,r))^k else 0 := by
      simp [starMoment,isStar,coordPoint,radial]
    simp only [Mode.positive,ite_true,he]
    rw [sum_eq_single j]
    · rw [ite_eq_left hj]
    · intro j' _ hj'
      rw [ite_eq_right (fun h => hj' (huniq j' h))]
    · simp
  · simp [starMoment,isStar,hm]

theorem starMoment_sum (n k : ℕ) :
    (∑ i ∈ band n true, starMoment k i) =
      (1/2:ℝ)*(prefixMoment .twoPos (cap n .twoPos) k/(Mode.twoPos.slope:ℝ)^k) := by
  classical
  unfold band
  rw [sum_filter,Fintype.sum_sigma' (fun b : (cells n : Type) => fun j : Fiber b.val =>
    if b.val.1.positive = true then starMoment k (⟨b,j⟩ : RootIndex n) else 0)]
  simp_rw [starMoment_fiber k]
  change (∑ b ∈ (cells n).attach, if b.val.1 = .twoPos then (radius b.val)^k else 0) = _
  rw [sum_attach (cells n) (fun b => if b.1 = .twoPos then (radius b)^k else 0),
    sum_cells,sum_eq_single .twoPos]
  · simp only [ite_true]
    rw [radii,sum_filter,prefixMoment_cells]
    simp only [div_eq_mul_inv,sum_mul,mul_sum]
    apply sum_congr rfl
    intro r _
    by_cases hr : allowed .twoPos r
    · have hd : degree .twoPos r = 2 := by simp [degree,step,divisor,cut,split,Mode.slope]
      simp only [hr,ite_true,rowWeight,hd,radius,Mode.slope,Nat.cast_ofNat]
      rw [div_pow]
      ring
    · simp [hr,rowWeight]
  · intro m _ hm
    simp [hm]
  · simp

theorem starMoment_limit {k : ℕ} (hk : k ≤ 2) :
    Tendsto (fun n => (∑ i ∈ band n true, starMoment k i)/(n:ℝ)^(k+1)) atTop
      (𝓝 ((z:ℝ)^(k+1)/(2*(k+1:ℕ)))) := by
  have h := (mode_moment_lim .twoPos hk).const_mul (1/2:ℝ)
  simp only [modeDensity,Mode.cutoff,Nat.cast_one,one_mul] at h
  convert h using 1
  · funext n
    rw [starMoment_sum,mul_div_assoc]
  · congr 1
    ring

theorem starCount_limit :
    Tendsto (fun n => (∑ i ∈ band n true, starMoment 0 i)/(n:ℝ)) atTop (𝓝 ((z:ℝ)/2)) := by
  simpa using starMoment_limit (k := 0) (by decide)

theorem starLinear_limit :
    Tendsto (fun n => (∑ i ∈ band n true, starMoment 1 i)/(n:ℝ)^2) atTop (𝓝 ((z:ℝ)^2/4)) := by
  convert starMoment_limit (k := 1) (by decide) using 1
  norm_num

end FibFrame.Gates
