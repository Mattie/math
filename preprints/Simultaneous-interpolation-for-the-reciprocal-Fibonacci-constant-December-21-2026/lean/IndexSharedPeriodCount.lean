module

public import IndexSharedPeriodGeometry
public import IndexPlusMiddleCount

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing FibonacciMassCross
namespace FibFrame.Gates

def indexSharedSixShift (d : ℕ) : ℤ := 2*((d%2:ℕ):ℤ)
def indexSharedSixLabel (d : ℕ) (t : ℤ) : ℤ := 4*t+indexSharedSixShift d

def indexSharedSixLo (n d : ℕ) : ℝ := max 0 ((d:ℝ)/3-(Numeric.e:ℝ)*n)
def indexSharedSixHi (n d : ℕ) : ℝ := min ((d:ℝ)/8) ((Numeric.u:ℝ)*n)

def indexSharedSixSlots (n d : ℕ) : Finset ℤ :=
  Finset.Icc ⌈(2*indexSharedSixLo n d+2-indexSharedSixShift d)/4⌉
    ⌊(2*indexSharedSixHi n d-2-indexSharedSixShift d)/4⌋

def indexSharedSixAssign (d : ℕ) (t : ℤ) : Cell × IndexLabel :=
  (indexSharedSixCell d (indexSharedSixLabel d t),(indexSharedSixLabel d t,false))

def indexSharedSixAssigned (n d : ℕ) := (indexSharedSixSlots n d).image (indexSharedSixAssign d)

def indexSharedSixLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel :=
  ((indexSharedSixAssigned n d).filter (fun a => a.1=indexCells n i)).image Prod.snd

theorem indexSharedSix_point {n d : ℕ} {t : ℤ} (ht : t ∈ indexSharedSixSlots n d) :
    let w := indexSharedSixLabel d t
    w%2=0 ∧ (w/2-(d:ℤ))%2=0 ∧ 2 ≤ w ∧ 12*w+24 ≤ 3*(d:ℤ) ∧
      (w:ℝ) ≤ 2*(Mode.onePos.cutoff:ℝ)*n ∧ indexSharedSixCell d w ∈ cells n := by
  dsimp only
  let w := indexSharedSixLabel d t
  have hW : (w:ℤ)=4*t+2*((d%2:ℕ):ℤ) := rfl
  have hLift : (w:ℝ)=4*(t:ℝ)+indexSharedSixShift d := by
    exact_mod_cast (show w=4*t+indexSharedSixShift d from rfl)
  have hEven : w%2=0 := by omega
  have hPhase : (w/2-(d:ℤ))%2=0 := by omega
  rw [indexSharedSixSlots,Finset.mem_Icc,Int.ceil_le,Int.le_floor] at ht
  have hLo : 2*indexSharedSixLo n d+2 ≤ (w:ℝ) := by linarith only [hLift,ht.1]
  have hHi : (w:ℝ) ≤ 2*indexSharedSixHi n d-2 := by linarith only [hLift,ht.2]
  have hPos : 2 ≤ w := by
    have hh : 0 ≤ indexSharedSixLo n d := le_max_left _ _
    exact_mod_cast (show (2:ℝ) ≤ (w:ℝ) by linarith only [hLo,hh])
  have htop : 12*w+24 ≤ 3*(d:ℤ) := by
    have hh : indexSharedSixHi n d ≤ (d:ℝ)/8 := min_le_left _ _
    exact_mod_cast (show 12*(w:ℝ)+24 ≤ 3*(d:ℝ) by linarith only [hHi,hh])
  have hCap : (w:ℝ) ≤ 2*(Mode.onePos.cutoff:ℝ)*n := by
    change (w:ℝ) ≤ 2*(Numeric.u:ℝ)*n
    have hh : indexSharedSixHi n d ≤ (Numeric.u:ℝ)*n := min_le_right _ _
    linarith only [hHi,hh]
  have hRem : (((2*(d:ℤ)-3*w).toNat:ℕ):ℤ)=2*(d:ℤ)-3*w := by omega
  have hRoom : (d:ℝ)/3-(Numeric.e:ℝ)*n ≤ indexSharedSixLo n d := le_max_right _ _
  refine ⟨hEven,hPhase,hPos,htop,hCap,mem_cells_real.mpr ⟨?_,?_⟩⟩
  · change 0 < (2*(d:ℤ)-3*w).toNat ∧ 4 ∣ (2*(d:ℤ)-3*w).toNat
    omega
  · change ((2*(d:ℤ)-3*w).toNat:ℝ) ≤ 6*(Numeric.e:ℝ)*n
    have hh : ((2*(d:ℤ)-3*w).toNat:ℝ)=2*(d:ℝ)-3*(w:ℝ) := by exact_mod_cast hRem
    linarith only [hh,hLo,hRoom]

theorem mem_indexSharedSixLabels {n d : ℕ} {i : IndexCellNumber n} {a : IndexLabel} :
    a ∈ indexSharedSixLabels n d i ↔ ∃ t ∈ indexSharedSixSlots n d,
      indexCells n i = indexSharedSixCell d (indexSharedSixLabel d t) ∧ a=(indexSharedSixLabel d t,false) := by
  constructor
  · intro ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hb,hi⟩ := Finset.mem_filter.mp hb
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
    exact ⟨t,ht,hi.symm,rfl⟩
  · rintro ⟨t,ht,hi,rfl⟩
    exact Finset.mem_image.mpr ⟨indexSharedSixAssign d t,
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t,ht,rfl⟩,hi.symm⟩,rfl⟩

theorem indexSharedSixLabelCount_eq (n d : ℕ) :
    (∑ i, (indexSharedSixLabels n d i).card) = (indexSharedSixSlots n d).card := by
  classical
  let S := indexSharedSixAssigned n d
  have hS : (S : Set (Cell × IndexLabel)).MapsTo Prod.fst (cells n : Set Cell) := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ha
    exact (indexSharedSix_point ht).2.2.2.2.2
  have hF := Finset.card_eq_sum_card_fiberwise (s:=S) (t:=cells n) hS
  rw [← Finset.sum_attach] at hF
  have hh (i : IndexCellNumber n) :
      (indexSharedSixLabels n d i).card = (S.filter (fun x => x.1 = indexCells n i)).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy
  simp_rw [hh]
  have hIndex : (∑ i : IndexCellNumber n, (S.filter (fun x => x.1 = indexCells n i)).card) =
      ∑ b ∈ (cells n).attach, (S.filter (fun x => x.1 = b.val)).card :=
    Fintype.sum_equiv (indexOrder n) _ _ (fun _ => rfl)
  rw [hIndex,← hF]
  change ((indexSharedSixSlots n d).image (indexSharedSixAssign d)).card = _
  apply Finset.card_image_of_injective
  intro s t hst
  have eq := congrArg (fun b : Cell × IndexLabel => b.2.1) hst
  change indexSharedSixLabel d s = indexSharedSixLabel d t at eq
  unfold indexSharedSixLabel at eq
  omega

theorem indexSharedSix_width (n d : ℕ) :
    max 0 (indexSharedSixHi n d-indexSharedSixLo n d) =
      rankRamp ((Numeric.e:ℝ)+Numeric.u) 3 n d - rankRamp Numeric.u 8 n d - rankRamp Numeric.e 3 n d := by
  let E := (Numeric.e:ℝ)*n
  let U := (Numeric.u:ℝ)*n
  let x := (d:ℝ)/3
  let y := (d:ℝ)/8
  have hU : 0 ≤ U := mul_nonneg (by norm_num [Numeric.u]) (by positivity)
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hEU : 5*U ≤ 3*E := by
    have h := mul_le_mul_of_nonneg_right (show 5*(Numeric.u:ℝ) ≤ 3*(Numeric.e:ℝ) by
      norm_num [Numeric.u,Numeric.e]) (Nat.cast_nonneg (α:=ℝ) n)
    dsimp [U,E]
    linarith only [h]
  have hxy : 3*x=8*y := by dsimp [x,y]; ring
  change max 0 (min y U-max 0 (x-E)) =
    max 0 ((n:ℝ)*((Numeric.e:ℝ)+Numeric.u)-x)-max 0 ((n:ℝ)*Numeric.u-y)-
      max 0 ((n:ℝ)*Numeric.e-x)
  rw [show ((n:ℝ)*((Numeric.e:ℝ)+Numeric.u)-x)=E+U-x by dsimp [E,U]; ring,
    show (n:ℝ)*Numeric.u-y=U-y by dsimp [U]; ring,
    show (n:ℝ)*Numeric.e-x=E-x by dsimp [E]; ring]
  rcases le_or_gt x E with hx|hx
  · have hL : max 0 (x-E)=0 := max_eq_left (by linarith only [hx])
    have hR : max 0 (E-x)=E-x := max_eq_right (by linarith only [hx])
    have hX : max 0 (E+U-x)=E+U-x := max_eq_right (by linarith only [hx,hU])
    rw [hL,sub_zero,max_eq_right (le_min hy hU),hR,hX]
    rcases le_or_gt U y with hh|hh
    · rw [min_eq_right hh,max_eq_left (by linarith only [hh])]
      ring
    · rw [min_eq_left hh.le,max_eq_right (by linarith only [hh])]
      ring
  · have hL : max 0 (x-E)=x-E := max_eq_right (by linarith only [hx])
    have hR : max 0 (E-x)=0 := max_eq_left (by linarith only [hx])
    rw [hL,hR,sub_zero]
    rcases le_or_gt U y with hh|hh
    · rw [min_eq_right hh,max_eq_left (sub_nonpos.mpr hh),sub_zero,show U-(x-E)=E+U-x by ring]
    · have h₁ : 0 ≤ y-(x-E) := by linarith only [hh,hEU,hxy]
      have h₂ : 0 ≤ E+U-x := by linarith only [hh,h₁]
      rw [min_eq_left hh.le,max_eq_right h₁,max_eq_right h₂,max_eq_right (by linarith only [hh])]
      ring

theorem indexSharedSixCount_lower (n d : ℕ) :
    (1/2:ℝ)*(rankRamp ((Numeric.e:ℝ)+Numeric.u) 3 n d-rankRamp Numeric.u 8 n d-rankRamp Numeric.e 3 n d)-2 ≤
      ((∑ i, (indexSharedSixLabels n d i).card : ℕ):ℝ) := by
  rw [indexSharedSixLabelCount_eq,← indexSharedSix_width]
  let a := (2*indexSharedSixLo n d+2-indexSharedSixShift d)/4
  let b := (2*indexSharedSixHi n d-2-indexSharedSixShift d)/4
  let x := indexSharedSixHi n d-indexSharedSixLo n d
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.sub_one_lt_floor b
  have h₃ : (⌊b⌋+1-⌈a⌉:ℤ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℤ) := by omega
  have h₄ : (⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℝ) := by exact_mod_cast h₃
  have hh : b-a = (1/2:ℝ)*x-1 := by unfold a b x; ring
  change (1/2:ℝ)*max 0 x-2 ≤ ((Finset.Icc ⌈a⌉ ⌊b⌋).card:ℝ)
  rw [Int.card_Icc]
  rcases le_or_gt x 0 with h|h
  · rw [max_eq_left h]
    exact le_trans (by norm_num : (1/2:ℝ)*0-2 ≤ 0) (Nat.cast_nonneg _)
  · rw [max_eq_right h.le]
    linarith only [h₁,h₂,h₄,hh]


end FibFrame.Gates
