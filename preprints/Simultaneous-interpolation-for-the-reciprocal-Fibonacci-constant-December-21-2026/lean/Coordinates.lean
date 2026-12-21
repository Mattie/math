module

public import FlagRank
public import MinorPair
public import GateOrder

@[expose] public section

/- Coordinates of the interpolation problem. Keeping the two jets separate
makes the lower estimate use only the finite projection. -/
set_option autoImplicit false
noncomputable section
open Thin Polynomial Function FibonacciPrimary FibonacciSpacing
namespace FibFrame.Gates
open Packed
abbrev Source (k : ℕ) := Fin k ⊕ Fin k
abbrev GateCoord (n : ℕ) := Σ b : (cells n : Type), Fin (poly b.val.1 b.val.2).natDegree
abbrev AnalyticCoord (J : ℕ) := Fin J ⊕ Fin J
abbrev FiniteCoord (n : ℕ) := GateCoord n ⊕ Fin (gridCount n)
abbrev Target (n J : ℕ) := FiniteCoord n ⊕ AnalyticCoord J

theorem target_card (n J : ℕ) : Fintype.card (Target n J) = equations n J := by
  rw [eqns_total, Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,Fintype.card_sigma]
  simp only [Fintype.card_fin,natDegree_poly]
  rw [← Finset.sum_attach (cells n) (fun b => degree b.1 b.2)]
  rw [two_mul,add_comm (J+J),add_right_comm _ (J + J) (gridCount n)]
  rfl

variable {k n J : ℕ}

def pairCoords {R : Type*} [CommRing R] (k : ℕ) :
    (Source k → R) →ₗ[R] (degreeLT R k × degreeLT R k) where
  toFun x := ((degreeLTEquiv R k).symm (fun i => x (.inl i)),
    (degreeLTEquiv R k).symm (fun i => x (.inr i)))
  map_add' x y := Prod.ext ((degreeLTEquiv R k).symm.map_add (fun i => x (.inl i)) (fun i => y (.inl i)))
    ((degreeLTEquiv R k).symm.map_add (fun i => x (.inr i)) (fun i => y (.inr i)))
  map_smul' c x := Prod.ext ((degreeLTEquiv R k).symm.map_smul c (fun i => x (.inl i)))
    ((degreeLTEquiv R k).symm.map_smul c (fun i => x (.inr i)))

theorem pairCoords_onto {R : Type*} [CommRing R] (k : ℕ) : Surjective (pairCoords (R:=R) k) := by
  rintro ⟨x,y⟩
  exact ⟨Sum.elim (degreeLTEquiv R k x) (degreeLTEquiv R k y),
    Prod.ext ((degreeLTEquiv R k).symm_apply_apply x) ((degreeLTEquiv R k).symm_apply_apply y)⟩

abbrev Output (n J : ℕ) := LocalTargets (moduli (n:=n) J) J

def readOut (y : Output n J) : Target n J → GoldenField
  | .inl (.inl ⟨b,i⟩) => (y.1 (some (.inl b))).val.coeff i
  | .inl (.inr i) => (y.1 (some (.inr i))).val.coeff 0
  | .inr (.inl i) => (y.1 none).val.coeff i
  | .inr (.inr i) => y.2.val.coeff i

def readLinear (n J : ℕ) : Output n J →ₗ[GoldenField] Target n J → GoldenField where
  toFun := readOut
  map_add' x y := by
    funext i
    rcases i with ((⟨b,i⟩|i)|(i|i)) <;> simp [readOut]
  map_smul' c x := by
    funext i
    rcases i with ((⟨b,i⟩|i)|(i|i)) <;> simp [readOut]

theorem read_inj (n J : ℕ) : Injective (readLinear n J) := by
  intro x y h
  change readOut x = readOut y at h
  apply Prod.ext
  · funext i
    apply (degreeLTEquiv GoldenField _).injective
    funext j
    cases i with
    | none =>
      have hj : j.val < J := by simpa [moduli] using j.isLt
      exact congrFun h (.inr (.inl ⟨j.val,hj⟩))
    | some i =>
      cases i with
      | inl b =>
        have hj : j.val < (poly b.val.1 b.val.2).natDegree := by
          rw [natDegree_poly]
          simpa only [moduli,finiteG,degree_G] using j.isLt
        exact congrFun h (.inl (.inl ⟨b,⟨j.val,hj⟩⟩))
      | inr i =>
        have hj : j.val < 1 := by simpa [moduli,finiteG,testG] using j.isLt
        change (x.1 _).val.coeff j.val = (y.1 _).val.coeff j.val
        rw [show j.val = 0 by omega]
        exact congrFun h (.inl (.inr i))
  · apply (degreeLTEquiv GoldenField _).injective
    funext j
    have hj : j.val < J := by simpa using j.isLt
    exact congrFun h (.inr (.inr ⟨j.val,hj⟩))

theorem read_onto (n J : ℕ) : Surjective (readLinear n J) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp (read_inj n J)
  rw [Module.finrank_fintype_fun_eq_card,target_card,finrank_localTargets]
  rfl

def fieldSystem (n J : ℕ) (u v : ℤ) (k : ℕ) :=
  (readLinear n J).comp ((system n J u v k).comp (pairCoords k))
def fieldMatrix (n J : ℕ) (u v : ℤ) (k : ℕ) :=
  LinearMap.toMatrix' (fieldSystem n J u v k)

theorem fieldMatrix_onto {w : ℝ} (hw : 2 < w) (hex : Exceptional sumFib w)
    (n J : ℕ) (u v : ℤ) (hv : v ≠ 0) :
    Surjective (fieldMatrix n J u v (inputDegree n J+1)).mulVec := by
  have hs := (read_onto n J).comp ((system_onto hw hex n J u v hv).comp (pairCoords_onto _))
  change Surjective (fieldMatrix n J u v (inputDegree n J+1)).mulVecLin
  rw [fieldMatrix,LinearMap.mulVecLin_toMatrix']
  exact hs

end FibFrame.Gates
