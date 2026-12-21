module

public import IndexPlusGate

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass
namespace FibFrame.Gates

variable {p e d n : ℕ}

theorem indexPlusLeft_lt_right (upper : Bool) (d : ℕ) (hd : 0 < d) :
    indexPlusLeft upper*d < indexPlusRight upper*d := by
  cases upper <;> norm_num [indexPlusLeft,indexPlusRight,indexPlusLeftLayer,indexPlusRightLayer] <;> omega

theorem indexPlus_tail (h : IndexRootParameters p e d) (hd : 200 ≤ d)
    (upper : Bool) (w : ℤ) (s : Bool) (hw : w%2=1)
    (hl : indexPlusLeft upper*d < 12*w) (hr : indexPlusRight upper*d+24 ≤ 12*w) :
    let H := height .sixPos (indexPlusCell upper d w).2
    let k := indexTrim (12*w-indexPlusRight upper*d)
    k ≤ H ∧ (indexTail true k (H-k)).map (indexEval p e d (w,s)) = indexZeroBlock := by
  dsimp only
  let H := height .sixPos (indexPlusCell upper d w).2
  let k := indexTrim (12*w-indexPlusRight upper*d)
  have hS := indexSpan_height (indexPlusCell upper d w)
  rw [indexPlusCell_span upper d w hl] at hS
  change 48*((H:ℤ)-2) ≤ 12*w-indexPlusLeft upper*d ∧
    12*w-indexPlusLeft upper*d < 48*((H:ℤ)-1) at hS
  have hK := indexTrim_bounds (12*w-indexPlusRight upper*d) (by omega)
  have hLR := indexPlusLeft_lt_right upper d h.d_pos
  have hKH : k ≤ H := by dsimp [k]; omega
  refine ⟨hKH,?_⟩
  change (indexTail true k (H-k)).map _ = _
  rw [indexTail_at_forward h,Nat.add_sub_of_le hKH]
  let w₀ := w-4*(H:ℤ)
  have h₀ : 12*w₀+24 ≤ indexPlusLeft upper*d := by dsimp [w₀]; omega
  have h₁ : indexPlusRight upper*d+24 ≤ 12*(w₀+4*((H-k:ℕ):ℤ)) := by dsimp [w₀,k]; omega
  obtain ⟨l,r,hle,hP⟩ := indexPlus_contains_pair upper d (H-k) w₀ hd h₀ h₁ (by dsimp [w₀]; omega)
  exact indexRootPlus_slice h hd upper w₀ s l r (H-k) hle hP

theorem indexPlus_band_pos (upper : Bool) (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : w%2=1) (m : Mode) (r : ℕ)
    (hr : allowed m r) (hp : m.positive = true)
    (hl : indexPlusLeft upper*d-400 ≤ indexGateCenter m r w)
    (hu : indexGateCenter m r w ≤ indexPlusRight upper*d+400)
    (hNo8 : m = .eightPos → indexGateCenter m r w ≠ indexPlusRight upper*d) :
    IsUnit (indexEval p e d (w,s) (poly m r)) ∨ (m,r) = indexPlusCell upper d w := by
  by_cases hRank : (2*(d:ℤ)) ∣ indexGateNumerator m r w
  · obtain ⟨l,hlr⟩ := hRank
    have hc := indexGateCenter_eq m r d w l hlr
    have hL := index_band_integer (show 400 < (d:ℤ) by exact_mod_cast hd) (hc ▸ hl) (hc ▸ hu)
    have hR := hr.1
    cases m <;> try contradiction
    case sixPos =>
      have hll : l = indexPlusLeftLayer upper := by
        cases upper <;> norm_num [Mode.slope,indexPlusLeft,indexPlusRight,indexPlusLeftLayer,indexPlusRightLayer] at hL ⊢ <;> omega
      subst l
      right
      refine Prod.ext rfl ?_
      change r = (indexPlusRem upper d w).toNat
      cases upper <;> norm_num [indexGateNumerator,Mode.slope,Mode.positive,indexPlusRem,indexPlusLeftLayer] at hlr ⊢ <;> omega
    case sixOther =>
      have hll : l = indexPlusLeftLayer upper := by
        cases upper <;> norm_num [Mode.slope,indexPlusLeft,indexPlusRight,indexPlusLeftLayer,indexPlusRightLayer] at hL ⊢ <;> omega
      subst l
      apply Or.inl
      exact indexPlus_exclude_sixOther h upper w s r hr hw (by
        cases upper <;> norm_num [indexGateNumerator,Mode.slope,Mode.positive,indexPlusRem,indexPlusLeftLayer] at hlr ⊢ <;> omega)
    case eightPos =>
      have hll : l = indexPlusRightLayer upper := by
        cases upper <;> norm_num [Mode.slope,indexPlusLeft,indexPlusRight,indexPlusLeftLayer,indexPlusRightLayer] at hL ⊢ <;> omega
      subst l
      exact (hNo8 rfl (by simpa [indexPlusRight,Mode.slope] using hc)).elim
    case onePos =>
      exfalso
      cases upper <;> norm_num [Mode.slope,indexPlusLeft,indexPlusRight,indexPlusLeftLayer,indexPlusRightLayer] at hL <;> omega
    case twoPos =>
      exfalso
      cases upper <;> norm_num [Mode.slope,indexPlusLeft,indexPlusRight,indexPlusLeftLayer,indexPlusRightLayer] at hL <;> omega
  · exact Or.inl (indexEval_unit_of_not_rank h _ hr hRank)

def indexPlusWindowLo (upper : Bool) (n d : ℕ) : ℝ :=
  (indexPlusRight upper:ℝ)*d/12+2*(Mode.eightPos.cutoff:ℝ)*n+2

def indexPlusWindowHi (upper : Bool) (n d : ℕ) : ℝ :=
  (indexPlusLeft upper:ℝ)*d/12+2*(Mode.sixPos.cutoff:ℝ)*n

theorem indexPlusWindow_room (upper : Bool) (n d : ℕ) (w : ℤ)
    (hlo : indexPlusWindowLo upper n d ≤ (w:ℝ)) :
    indexPlusRight upper*d+24 ≤ 12*w := by
  have hcut := (cutoff_range .eightPos).1
  have hh : 0 ≤ (Mode.eightPos.cutoff:ℝ)*(n:ℝ) := by positivity
  unfold indexPlusWindowLo at hlo
  have hp : (indexPlusRight upper:ℝ)*d+24 ≤ 12*(w:ℝ) := by linarith only [hlo,hh]
  exact_mod_cast hp

theorem indexPlusCell_mem (upper : Bool) (n d : ℕ) (w : ℤ)
    (hd : 0 < d) (hlo : indexPlusWindowLo upper n d ≤ (w:ℝ))
    (hhi : (w:ℝ) ≤ indexPlusWindowHi upper n d) :
    indexPlusCell upper d w ∈ cells n := by
  have hR := indexPlusWindow_room upper n d w hlo
  have hLR := indexPlusLeft_lt_right upper d hd
  have hl : indexPlusLeft upper*d < 12*w := by omega
  refine mem_cells_real.mpr ⟨indexPlusCell_allowed upper d w hl,?_⟩
  have he := indexPlusCell_span upper d w hl
  have hh : 4*((indexPlusCell upper d w).2:ℝ) = 12*(w:ℝ)-(indexPlusLeft upper:ℝ)*d := by
    simp only [indexSpan,indexPlusCell,Mode.slope,Nat.reduceDiv,Nat.cast_ofNat] at he
    exact_mod_cast he
  change ((indexPlusCell upper d w).2:ℝ) ≤ 6*(Mode.sixPos.cutoff:ℝ)*n
  unfold indexPlusWindowHi at hhi
  linarith only [hh,hhi]

theorem indexPlus_earlier_unit (upper : Bool) (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : w%2=1) (hlo : indexPlusWindowLo upper n d ≤ (w:ℝ))
    {i j : IndexCellNumber n} (hi : indexCells n i = indexPlusCell upper d w)
    (hj : j ∈ indexEarlierHigh (indexCells n) i (indexTrim (12*w-indexPlusRight upper*d))) :
    IsUnit (indexEval p e d (w,s) (indexGate (indexCells n j))) := by
  have hR := indexPlusWindow_room upper n d w hlo
  have hLR := indexPlusLeft_lt_right upper d h.d_pos
  have hl : indexPlusLeft upper*d < 12*w := by omega
  have hj₀ := (Finset.mem_filter.mp hj).1
  have hjH := (Finset.mem_filter.mp hj).2
  have hjs := (Finset.mem_filter.mp hj₀).2.1
  have hsign := (Finset.mem_filter.mp hj₀).2.2
  rw [hi] at hsign
  change (indexCells n j).1.positive = true at hsign
  have hv := indexSpan_earlier n hj₀
  rw [hi,indexPlusCell_span upper d w hl] at hv
  have hC := indexGateCenter_eq_span (indexCells n j) w
  simp only [hsign,ite_true] at hC
  have hT := (indexTrim_bounds (12*w-indexPlusRight upper*d) (by omega)).2
  have hHeight := (indexSpan_height (indexCells n j)).1
  have hNo8 (hm : (indexCells n j).1 = .eightPos) :
      indexGateCenter (indexCells n j).1 (indexCells n j).2 w ≠ indexPlusRight upper*d := by
    intro he
    have hb := (mem_cells_real.mp (indexOrder n j).property).2
    change ((indexCells n j).2:ℝ) ≤ ((indexCells n j).1.slope:ℝ)*((indexCells n j).1.cutoff:ℝ)*n at hb
    rw [hm] at hb he
    change ((indexCells n j).2:ℝ) ≤ 8*(Mode.eightPos.cutoff:ℝ)*n at hb
    simp [indexGateCenter,Mode.slope,Mode.positive] at he
    have he' : 12*(w:ℝ)-3*((indexCells n j).2:ℝ) = (indexPlusRight upper:ℝ)*d := by exact_mod_cast he
    unfold indexPlusWindowLo at hlo
    linarith only [hb,he',hlo]
  rcases indexPlus_band_pos upper h hd w s hw _ _ (indexCells_allowed n j) hsign
      (by omega) (by omega) hNo8 with hU|he
  · exact hU
  · exact (hjs.ne (indexCells_inj n (he.trans hi.symm))).elim

theorem indexPlus_charge (upper : Bool) (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : w%2=1) (hlo : indexPlusWindowLo upper n d ≤ (w:ℝ))
    (i : IndexCellNumber n) (hi : indexCells n i = indexPlusCell upper d w) :
    IndexCharged (indexCells n) i p e d (w,s) := by
  have hR := indexPlusWindow_room upper n d w hlo
  have hLR := indexPlusLeft_lt_right upper d h.d_pos
  have hl : indexPlusLeft upper*d < 12*w := by omega
  let H := height (indexCells n i).1 (indexCells n i).2
  let k := indexTrim (12*w-indexPlusRight upper*d)
  obtain ⟨hk,hTail⟩ := indexPlus_tail h (by omega) upper w s hw hl hR
  have hK : k ≤ H := by change k ≤ height (indexCells n i).1 (indexCells n i).2; rw [hi]; exact hk
  have hRoot : indexEval p e d (w,s) (indexGate (indexCells n i)) = 0 := by
    rw [hi]
    apply indexPlus_sixPos_root h upper w s _ (indexPlusCell_allowed upper d w hl).1 hw
    exact Int.toNat_of_nonneg (indexPlusRem_pos upper d w hl).le
  refine indexGate_charge_short (indexCells_inj n) (indexCells_allowed n)
    i (w,s) k (H-k) (Nat.add_sub_of_le hK) hRoot ?_ ?_
  · change (indexTail (indexCells n i).1.positive k
      (height (indexCells n i).1 (indexCells n i).2-k)).map _ = _
    rw [hi]
    exact hTail
  · exact fun _ hj => indexPlus_earlier_unit upper h hd w s hw hlo hi hj

end FibFrame.Gates
