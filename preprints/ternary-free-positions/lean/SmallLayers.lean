module

public import CarrySelect

@[expose] public section

/-! The first seven actual rows classify the small layers under the low square bound. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap
open Erdos406Runs.Witness Erdos406Runs.Restart Paired Paired.Balanced

private def units : ℕ → List ℤ
  | 0 => [1]
  | k+1 => (units k).flatMap fun w => [w, w+3^(k+1)]

private def middle (x : ℤ) : ℕ → List ℤ
  | 0 => [0]
  | k+1 =>
    ((middle x k).flatMap fun w => [w, w+3^k]).filter fun w =>
      (List.range 7).all fun j => decide (bit (w+aa j*x^2) k ≤ 1)

private def offset (a j : ℕ) (x Z : ℤ) : ℤ :=
  upperRow j x Z 0 + (Z+aa j*x^2)/3^(a-1)

private def compatible (a : ℕ) (x Z : ℤ) : Bool :=
  (List.range a).all fun k =>
    let signs := (List.range 7).map fun j => sdigit (offset a j x Z) k
    (signs.all fun s => decide (0 ≤ s)) || (signs.all fun s => decide (s ≤ 0))

private def passes (a : ℕ) : List ℤ :=
  let candidates := (units ((a-1)/2)).filter fun x => decide (x^2 < (3:ℤ)^a ∧ x ≠ 1)
  candidates.filter fun x =>
    (middle x (a-1)).any (compatible a x)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private lemma passes_eq {a : ℕ} (ha : 2 ≤ a) (hb : a ≤ 16) :
    passes a = if a = 5 then [13] else [] := by
  interval_cases a <;> decide +kernel

private lemma prefix_succ (x : ℤ) (k : ℕ) :
    x%3^(k+1) = x%3^k + 3^k*bit x k := by
  rw [bit, pow_succ, Int.emod_def x (3^k*3), Int.emod_def x (3^k),
    Int.emod_def (x/3^k) 3, Int.ediv_ediv_of_nonneg (pos3i k).le]
  ring

private lemma bit_nonneg (x : ℤ) (k : ℕ) : 0 ≤ bit x k := Int.emod_nonneg _ (by decide)

private lemma extend_mem {ws : List ℤ} {w : ℤ} {k : ℕ}
    (hw : w%3^k ∈ ws) (hb : bit w k ≤ 1) :
    w%3^(k+1) ∈ ws.flatMap fun y => [y, y+3^k] := by
  rw [List.mem_flatMap]
  refine ⟨_,hw,?_⟩
  have h := bit_nonneg w k
  have hd : bit w k = 0 ∨ bit w k = 1 := by omega
  rcases hd with hd | hd <;> simp [prefix_succ, hd]

private lemma mem_units {x : ℤ} {n : ℕ} (cx : CleanTo n x) (hx : x%3 = 1)
    (k : ℕ) (hk : k+1 ≤ n) : x%3^(k+1) ∈ units k := by
  induction k with
  | zero => simpa [units] using hx
  | succ k ih =>
    exact extend_mem (ih (by omega)) (cx.bit_le (k+1) (by omega))

private lemma mem_middle {x Z : ℤ} {n : ℕ}
    (sq : ∀ j ≤ 6, CleanTo n (Z+aa j*x^2))
    (k : ℕ) (hk : k ≤ n) : Z%3^k ∈ middle x k := by
  have cZ : CleanTo n Z := by
    simpa only [show aa 0 = 0 by rfl, zero_mul, add_zero] using sq 0 (by decide)
  induction k with
  | zero => simp [middle]
  | succ k ih =>
    rw [middle, List.mem_filter]
    refine ⟨extend_mem (ih (by omega)) (cZ.bit_le k (by omega)), ?_⟩
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro j hj
    have hm : Z%3^(k+1) ≡ Z [ZMOD (3:ℤ)^(k+1)] := Int.emod_emod ..
    rw [bit_eq (hm.add_right (aa j*x^2)) (by omega : k < k+1)]
    exact (sq j (by omega)).bit_le k (by omega)

private lemma compatible_of_clean {a : ℕ} {x Z z : ℤ}
    (hZ₀ : 0 ≤ Z) (hZhi : Z < (3:ℤ)^(a-1))
    (rows : ∀ j ≤ 6, CleanTo a (upperRow j x Z z + (Z+aa j*x^2)/3^(a-1))) :
    compatible a x Z = true := by
  have shift (j : ℕ) :
      upperRow j x Z z + (Z+aa j*x^2)/3^(a-1) = z + offset a j x Z := by
    unfold offset upperRow
    ring
  simp only [shift] at rows
  have off₀ : offset a 0 x Z = 0 := by
    simp [offset, upperRow, show aa 0 = 0 by rfl,
      show Erdos406Runs.FirstZeroLow.B 0 = 0 by rfl, Int.ediv_eq_zero_of_lt hZ₀ hZhi]
  have cz : CleanTo a z := by simpa [off₀] using rows 0 (by decide)
  have hsign (k : ℕ) (hk : k < a) (j : ℕ) (hj : j ≤ 6) :
      sdigit (offset a j x Z) k = bit (z+offset a j x Z) k-bit z k := by
    have h := sdigit_sub ((tidy_clean ..).mpr cz) ((tidy_clean ..).mpr (rows j hj)) hk
    rwa [show z+offset a j x Z-z = offset a j x Z by ring] at h
  simp only [compatible, List.all_eq_true, List.mem_range, List.all_map,
    Function.comp_apply, Bool.or_eq_true, decide_eq_true_eq]
  intro k hk
  by_cases hz : bit z k = 0
  · left
    intro j hj
    rw [hsign k hk j (by omega), hz, sub_zero]
    exact bit_nonneg _ _
  · right
    intro j hj
    rw [hsign k hk j (by omega)]
    have h₁ := cz.bit_le k hk
    have h₂ := bit_nonneg z k
    have h₃ := (rows j (by omega)).bit_le k hk
    omega

/-- With seven clean actual rows and a nontrivial low block whose square fits
in the low width, the only small layer is the one with low block thirteen. -/
theorem small_layers {a e : ℕ} (ha : 2 ≤ a) (ha' : a ≤ 16)
    (he : Layer a e)
    (cl : ∀ j ≤ 6, CleanTo (height a+a) (actual a e j))
    (bound : (lowBlock a e)^2 < (3:ℤ)^a)
    (hx : lowBlock a e ≠ 1) :
    a=5 ∧ lowBlock a e=13 := by
  let x := lowBlock a e
  let Z := actual a e 0 / 3^a % 3^(a-1)
  let m := (a-1)/2
  have h₁ : 1 ≤ a := by omega
  have hp : AtPower a e x :=
    ⟨Nat.pos_of_ne_zero (fun h => he.2 (h.symm ▸ dvd_zero _)),he,rfl⟩
  have hw : Word a x := shorten (cl 0 (by omega)) (by unfold height; omega)
  have cx : CleanTo a x := of_word hw a
  have x₀ : 0 ≤ x := Int.emod_nonneg _ (pos3i _).ne'
  have xu : x%3 = 1 := by
    have hh := hw.clean 0 (by omega)
    rw [bit,pow_zero,Int.ediv_one] at hh
    have heq : actual a e 0 ≡ x [ZMOD (3:ℤ)^a] := (Int.emod_emod ..).symm
    have he3 := heq.of_dvd (pow_dvd_pow _ h₁)
    change actual a e 0%3=x%3 at he3
    have := layer_unit h₁ he
    omega
  have hml : m+1 ≤ a := by dsimp [m]; omega
  have hmh : a ≤ 2*(m+1) := by dsimp [m]; omega
  have xhi : x < (3:ℤ)^(m+1) := by
    have hpow := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) hmh
    rw [mul_comm, pow_mul] at hpow
    by_contra! hh
    change x^2 < (3:ℤ)^a at bound
    have hbase := pos3i (m+1)
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ x + (3:ℤ)^(m+1) by positivity)]
  have mx := mem_units cx xu m hml
  rw [Int.emod_eq_of_lt x₀ xhi] at mx
  have Z₀ : 0 ≤ Z := Int.emod_nonneg _ (pos3i _).ne'
  have Zhi : Z < (3:ℤ)^(a-1) := Int.emod_lt_of_pos _ (pos3i _)
  obtain ⟨sq, rows⟩ := power_blocks_with_carry h₁ hp cl le_rfl (Z := Z) rfl
  have mz := mem_middle sq (a-1) le_rfl
  rw [Int.emod_eq_of_lt Z₀ Zhi] at mz
  have member : x ∈ passes a := by
    rw [passes, List.mem_filter, List.mem_filter]
    exact ⟨⟨mx, decide_eq_true ⟨bound,hx⟩⟩,
      List.any_eq_true.mpr ⟨Z,mz,compatible_of_clean Z₀ Zhi rows⟩⟩
  rw [passes_eq ha ha'] at member
  split at member
  · exact ⟨‹a = 5›,List.mem_singleton.mp member⟩
  · exact (List.not_mem_nil member).elim

end Erdos406Runs.Intervals.Long.Gap
