module

public import IndexGateTail
public import IndexChargePath
public import IndexPrimitiveDouble

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Matrix Thin
open scoped BigOperators
namespace FibFrame.Gates
open Packed FibonacciSpacing

variable {R : Type*} [CommRing R]

theorem indexRow_mat (A : R × R) (M : Block R) :
    ![(indexRow A M).1,(indexRow A M).2] = ![A.1,A.2] ᵥ* M.mat := by
  funext i
  fin_cases i <;> simp [indexRow,Block.mat,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

private theorem indexMap_mat {S : Type*} [CommRing S] (f : R →+* S) (M : Block R) :
    (M.map f).mat = f.mapMatrix M.mat := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem indexZero_mat : (indexZeroBlock (S := R)).mat = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem indexRow_scale (A : R × R) (M : Block R) (c : R) :
    indexRow (c*A.1,c*A.2) M = (c*(indexRow A M).1,c*(indexRow A M).2) := by
  apply Prod.ext <;> simp only [indexRow] <;> ring

/-- Extract the early product before evaluating the vanishing tail. The
remaining factors can be cancelled after reduction because they are units. -/
theorem indexShort_charge {S : Type*} [CommRing S] (f : O[X] →+* S)
    (A : O[X] × O[X]) (L T : Block O[X]) (P Q : O[X]) (j : ℕ)
    (hEarly : P ∣ (indexRow A L).1 ∧ P ∣ (indexRow A L).2)
    (hTail : T.map f = indexZeroBlock) (hQ : IsUnit (f Q))
    (hP : P ≠ 0) (Y : O[X])
    (hY : P*Q*Y = A.1 * (chooseColumn (L.mul T) j).1 +
                      A.2 * (chooseColumn (L.mul T) j).2) :
    f Y = 0 := by
  obtain ⟨F₁,h₁⟩ := hEarly.1
  obtain ⟨F₂,h₂⟩ := hEarly.2
  let F := (F₁,F₂)
  have hAL : indexRow A L = (P*F.1,P*F.2) := Prod.ext h₁ h₂
  rw [indexRow_choice,indexRow_mul,hAL,indexRow_scale] at hY
  have hY' : Q*Y = (indexRow F T).1 + (j:O[X])*(indexRow F T).2 := by
    apply mul_left_cancel₀ hP
    rw [← mul_assoc,hY]
    ring
  have he := congrArg f hY'
  have hmap := indexRow_map f F T
  rw [hTail] at hmap
  have h₁ : f (indexRow F T).1 = 0 := by
    simpa [indexRow,indexZeroBlock] using congrArg Prod.fst hmap
  have h₂ : f (indexRow F T).2 = 0 := by
    simpa [indexRow,indexZeroBlock] using congrArg Prod.snd hmap
  simp only [map_mul,map_add,h₁,h₂,mul_zero,add_zero] at he
  exact hQ.mul_right_eq_zero.mp he

/-- A condition on the positive segment kills the reverse segment when
their connecting forward product vanishes. -/
theorem indexMiddle_charge (A : R × R) (L M : Block R)
    (i j : Fin 2) (hu : IsUnit (L.mat i j))
    (hZero : M.mul L = indexZeroBlock) (hA : indexRow A L = (0,0)) :
    indexRow A M.adj = (0,0) := by
  have hz : M.mat * L.mat = 0 := by
    rw [← indexBlock_mat_mul,hZero,indexZero_mat]
  have ha : ![A.1,A.2] ᵥ* L.mat = 0 := by
    rw [← indexRow_mat,hA]
    ext k
    fin_cases k <;> rfl
  have hh := FibonacciSpacing.middle_crossing L.mat M.mat i j hu hz ![A.1,A.2] ha
  have hadj : M.adj.mat = M.mat.adjugate := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two,Block.mat,Block.adj]
  rw [← hadj,← indexRow_mat] at hh
  exact Prod.ext (congrFun hh 0) (congrFun hh 1)

set_option maxHeartbeats 1200000 in
/-- The exceptional earlier factor can be divided out without losing the
charge when it has multiplicity two in the determinant of the first block. -/
theorem indexExceptional_charge {S : Type*} [CommRing S] (f : O[X] →+* S)
    (A : O[X] × O[X]) (B L T : Block O[X]) (P H Q : O[X]) (j : ℕ)
    (hEarly : P ∣ (indexRow A B).1 ∧ P ∣ (indexRow A B).2)
    (hLater : H ∣ (indexRow A (B.mul L)).1 ∧ H ∣ (indexRow A (B.mul L)).2)
    (hCoprime : IsCoprime (inclPoly H) (inclPoly P)) (hH : H.Monic)
    (hDouble : H^2 ∣ L.det) (hRoot : f H = 0) (hQ : IsUnit (f Q))
    (hP : P ≠ 0) (hTail : (L.mul T).map f = indexZeroBlock)
    (i k : Fin 2) (hPivot : IsUnit ((L.map f).mat i k))
    (Y : O[X])
    (hY : (P*H)*Q*Y = A.1 * (chooseColumn ((B.mul L).mul T) j).1 +
                        A.2 * (chooseColumn ((B.mul L).mul T) j).2) :
    f Y = 0 := by
  obtain ⟨F₁,h₁⟩ := hEarly.1
  obtain ⟨F₂,h₂⟩ := hEarly.2
  let F := (F₁,F₂)
  have hAB : indexRow A B = (P*F.1,P*F.2) := Prod.ext h₁ h₂
  rw [indexRow_mul,hAB,indexRow_scale] at hLater
  have strip (a : O[X]) (ha : H ∣ P*a) : H ∣ a := by
    apply (map_dvd_map goldenOrderIncl incl_injective hH).mp
    change inclPoly H ∣ inclPoly a
    exact hCoprime.dvd_of_dvd_mul_left (by simpa only [map_mul] using map_dvd inclPoly ha)
  obtain ⟨Y₁,hY₁⟩ := strip _ hLater.1
  obtain ⟨Y₂,hY₂⟩ := strip _ hLater.2
  let V := (Y₁,Y₂)
  have hV : indexRow F L = (H*V.1,H*V.2) := Prod.ext hY₁ hY₂
  have hv : H • (![V.1,V.2] : Fin 2 → O[X]) = ![F.1,F.2] ᵥ* L.mat := by
    rw [← indexRow_mat,hV]
    funext i
    fin_cases i <;> rfl
  have hd : L.mat.det = L.det := by simp [Block.mat,Block.det,Matrix.det_fin_two]
  have hz : f.mapMatrix L.mat * f.mapMatrix T.mat = 0 := by
    rw [← indexMap_mat,← indexMap_mat,← indexBlock_mat_mul,← Block.map_mul,hTail,indexZero_mat]
  obtain ⟨a,ha⟩ := hDouble
  have hh := index_double_path_charge L.mat T.mat ![V.1,V.2] ![F.1,F.2]
    H a hH.ne_zero (hd.trans ha) hv f hRoot hz i k (by change IsUnit ((f.mapMatrix L.mat) i k); rwa [← indexMap_mat])
  rw [← indexRow_mat] at hh
  rw [indexRow_choice,indexRow_mul A,indexRow_mul A,hAB,indexRow_scale,hV,
    indexRow_scale] at hY
  rw [indexRow_scale V T H] at hY
  have hY' : Q*Y = (indexRow V T).1 + (j:O[X])*(indexRow V T).2 := by
    apply mul_left_cancel₀ (mul_ne_zero hP hH.ne_zero)
    rw [← mul_assoc,hY]
    ring
  have he := congrArg f hY'
  have hf₁ : f (indexRow V T).1 = 0 := congrFun hh 0
  have hf₂ : f (indexRow V T).2 = 0 := congrFun hh 1
  simp only [map_mul,map_add,hf₁,hf₂,mul_zero,add_zero] at he
  exact hQ.mul_right_eq_zero.mp he

end FibFrame.Gates
