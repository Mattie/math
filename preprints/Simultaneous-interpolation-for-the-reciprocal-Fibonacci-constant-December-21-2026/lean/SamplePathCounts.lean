module

public import SampleSpecial

@[expose] public section

noncomputable section
namespace FibonacciSample
open Finset FibonacciMass FibonacciPrimary

instance (r : Row) : Decidable (halfModes r) := by unfold halfModes; infer_instance

def countP (r : Row) : ℕ := if halfModes r then 2 else 1
def countC (r : Row) : ℕ := if isSlopeOne r then 1 else 0
def countG (r : Row) : ℕ := if r.mode = .twoPos then 1 else 0

theorem side_jump (r : Row) (k : ℕ) :
    sideFloor r k true - sideFloor r k false =
      if r.mode.slope ∣ k*r.layer then 1 else 0 := by
  simp [sideFloor]

theorem jump_table {r : Row} (hr : r.Valid) :
    sideFloor r 6 true-sideFloor r 6 false+(sideFloor r 8 true-sideFloor r 8 false) = countP r ∧
    sideFloor r 7 true-sideFloor r 7 false = countC r := by
  simp only [side_jump]
  have hL := hr.1
  cases hm : r.mode <;> simp [countP,countC,halfModes,isSlopeOne,hm,Mode.slope,Mode.layerOK] at hL ⊢ <;>
    omega

theorem path_P_count {r : Row} {m d : ℕ} (hr : r.Valid) (hg : PathGeometry r m d) :
    (∑ j ∈ range (depth r m d), Pcount d (pathStart r m d+2*j)) = countP r := by
  rw [Pcount_path,← pathFinish,
    Nat.succ_div_of_not_dvd hg.finishExtra,Nat.succ_div_of_not_dvd hg.startExtra]
  have h := (jump_table hr).1
  rw [← hg.startFloor 6 (Or.inl rfl),← hg.finishFloor 6 (Or.inl rfl),
    ← hg.startFloor 8 (Or.inr (Or.inr rfl)),← hg.finishFloor 8 (Or.inr (Or.inr rfl))] at h
  have h6 : 6*pathStart r m d/d ≤ 6*pathFinish r m d/d :=
    Nat.div_le_div_right (by unfold pathFinish; omega)
  have h8 : 8*pathStart r m d/d ≤ 8*pathFinish r m d/d :=
    Nat.div_le_div_right (by unfold pathFinish; omega)
  omega

def extraSeven (r : Row) (m d : ℕ) : ℕ :=
  if r.mode = .twoPos ∧ ((7*pathFinish r m d/d:ℕ):ℤ) = sideFloor r 7 true+1
  then 1 else 0

theorem extraSeven_le (r : Row) (m d : ℕ) : extraSeven r m d ≤ 1 := by
  unfold extraSeven
  split <;> decide

theorem finish_seven_count {r : Row} {m d : ℕ} (hg : PathGeometry r m d) :
    ((7*pathFinish r m d/d:ℕ):ℤ) = sideFloor r 7 true+(extraSeven r m d:ℤ) := by
  by_cases h : r.mode = .twoPos
  · rcases hg.finishLucas h with h0|h1
    · have hn : ((7*pathFinish r m d/d:ℕ):ℤ) ≠ sideFloor r 7 true+1 := by omega
      have hno : ¬(r.mode = .twoPos ∧
          ((7*pathFinish r m d/d:ℕ):ℤ) = sideFloor r 7 true+1) := fun he => hn he.2
      rw [extraSeven,ite_eq_right hno]
      simpa only [Nat.cast_zero,add_zero] using h0
    · simp [extraSeven,h,h1]
  · simpa [extraSeven,h] using hg.finishFloor 7 (Or.inr (Or.inl ⟨rfl,h⟩))

theorem path_C_count {r : Row} {m d : ℕ} (hr : r.Valid) (hg : PathGeometry r m d) :
    (∑ j ∈ range (depth r m d), Ccount d (pathStart r m d+2*j)) = countC r+extraSeven r m d := by
  rw [Ccount_path,← pathFinish]
  have h := (jump_table hr).2
  have h1 := finish_seven_count hg
  rw [← hg.startFloor 7 (Or.inr (Or.inl rfl))] at h
  have h7 : 7*pathStart r m d/d ≤ 7*pathFinish r m d/d :=
    Nat.div_le_div_right (by unfold pathFinish; omega)
  omega

theorem path_G_count {r : Row} {m d : ℕ} (hr : r.Valid) (hg : PathGeometry r m d)
    (hacc : accepted r d) :
    (∑ j ∈ range (depth r m d), gHit d (pathStart r m d+2*j)) = countG r := by
  by_cases hm : r.mode = .twoPos
  · obtain ⟨j,hj,he⟩ := special_cross_exists hr hg hm hacc
    rw [sum_eq_single_of_mem j hj,gHit_local hr hg hacc (mem_range.mp hj)]
    · simp [countG,hm,he]
    · intro k hk hne
      rw [gHit_local hr hg hacc (mem_range.mp hk),ite_eq_right]
      rintro ⟨_,hk'⟩
      have h : (k:ℝ)=j := by linarith
      exact hne (by exact_mod_cast h)
  · rw [countG,ite_eq_right hm]
    exact sum_eq_zero fun j hj => by simp [gHit_local hr hg hacc (mem_range.mp hj),hm]

theorem path_L_count {r : Row} {m d : ℕ} (hr : r.Valid) (hg : PathGeometry r m d)
    (hacc : accepted r d) :
    (∑ j ∈ range (depth r m d), lucHit d (pathStart r m d+2*j+1)) = countG r := by
  rw [← path_G_count hr hg hacc]
  exact sum_congr rfl (fun j hj => by
    rw [shifted_luc_hit hr hg hacc (mem_range.mp hj) 1 (Or.inl rfl),gHit_local hr hg hacc (mem_range.mp hj)]
    push_cast
    rfl)

theorem Pcount_one_special {r : Row} {m d : ℕ} (hr : r.Valid) (hg : PathGeometry r m d)
    (hmode : isSlopeOne r) :
    ∃ j ∈ range (depth r m d), Pcount d (pathStart r m d+2*j) = 2 ∧
      ∀ i ∈ range (depth r m d), i ≠ j → Pcount d (pathStart r m d+2*i) = 0 := by
  let c := r.layer*d
  let a := pathStart r m d
  let h := depth r m d
  have he : crossing r d = (c:ℝ) := centre_one hmode
  have hlo : a < c := by exact_mod_cast (he ▸ hg.start_lt)
  have hhi : c < a+2*h := by exact_mod_cast (he ▸ hg.finish_gt)
  let j := (c-a-1)/2
  have hj : j ∈ range h := mem_range.mpr (by unfold j; omega)
  let t := a+2*j
  have htc : t < c ∧ c ≤ t+2 := by unfold t j; omega
  let u := 6*(c-t)-1
  let v := 8*(c-t)-2
  have hu : u ∈ range 12 := mem_range.mpr (by unfold u; omega)
  have hv : v ∈ range 16 := mem_range.mpr (by unfold v; omega)
  have h6 : 6*t+u+1=6*c := by unfold u; omega
  have h8 : 8*t+v+2=8*c := by unfold v; omega
  have h6d : d ∣ 6*c := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have h8d : d ∣ 8*c := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hP : 2 ≤ Pcount d t := by
    unfold Pcount
    have h1 := single_le_sum (f:=fun i => fibHit d (6*t+i+1)) (fun _ _ => Nat.zero_le _) hu
    have h2 := single_le_sum (f:=fun i => fibHit d (8*t+i+2)) (fun _ _ => Nat.zero_le _) hv
    rw [h6,fibHit,ite_eq_left h6d] at h1
    rw [h8,fibHit,ite_eq_left h8d] at h2
    omega
  have htot := path_P_count hr hg
  have hhalf : halfModes r := Or.inl hmode
  simp only [countP,hhalf,ite_true] at htot
  change (∑ i ∈ range h, Pcount d (a+2*i)) = 2 at htot
  have hsplit := sum_erase_add (s:=range h) (f:=fun i => Pcount d (a+2*i)) hj
  rw [htot] at hsplit
  change 2 ≤ Pcount d (a+2*j) at hP
  have hs0 : (∑ i ∈ (range h).erase j, Pcount d (a+2*i)) = 0 := by omega
  have hsingle : Pcount d (a+2*j) = 2 := by omega
  refine ⟨j,hj,hsingle,?_⟩
  intro i hi hne
  have hei := mem_erase.mpr ⟨hne,hi⟩
  have hle := single_le_sum (f:=fun i => Pcount d (a+2*i)) (fun _ _ => Nat.zero_le _) hei
  rw [hs0] at hle
  exact Nat.eq_zero_of_le_zero hle

end FibonacciSample
