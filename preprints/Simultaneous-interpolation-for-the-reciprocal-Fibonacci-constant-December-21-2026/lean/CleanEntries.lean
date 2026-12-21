module

public import GateEvaluation

@[expose] public section

/- Both archimedean computations will use this same complex matrix.
Its two sets of selected columns are related by reflection. -/
set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass Finset
open scoped goldenRatio
namespace FibFrame.Gates
open Packed
open FibonacciSpacing FibonacciPrimary
variable {n J N k : ℕ}

def flatGate (i : RootIndex n) (r : Bool) (j : ℕ) : ℂ :=
  (if i.1.val.1.positive then (coordPoint i)⁻¹ ^ (topDeg n-j) else coordPoint i ^ j) *
    component r (adjustedGate false i.1.val i.2)

def samplePoint (i : ℕ) : ℂ := plusComplex (goldenX i)
def sampleAt (i : Grid n) := gridStart n + i.val
def sampleHeight (i : Grid n) : ℝ := ((2*sampleAt i:ℕ):ℝ)

def flatSample (i : ℕ) (u v : ℤ) (r : Bool) (l : ℕ) : ℂ :=
  (samplePoint i)⁻¹ ^ l * plusComplex (component r (testZ i u v))

def flatJet (w : PowerSeries GoldenField) (t : ℕ) (r : Bool) (j : ℕ) : ℂ :=
  if r then (if j ≤ t then plusComplex (PowerSeries.coeff (t-j) w) else 0)
    else (if t = j then 1 else 0)

def cleanEntry (n : ℕ) (u v : ℤ) : Row n → Col n → ℂ
  | .inl (.inl i), q => flatGate i (side q) (exponent q)
  | .inl (.inr i), q => flatSample (sampleAt i) u v (side q) (topDeg n-exponent q)
  | .inr (.inl i), q => flatJet minusJet i.val (side q) (exponent q)
  | .inr (.inr i), q => flatJet plusJet i.val (side q) (topDeg n-exponent q)

def baseDet (n : ℕ) (u v : ℤ) (p : Pick n) :=
  (Matrix.of fun i j => cleanEntry n u v i (p j)).det

def gateShift (dual : Bool) (i : RootIndex n) : ℂ :=
  if dual then
    plusComplex mirrorRatio ^ height i.1.val.1 i.1.val.2 *
      if i.1.val.1.positive then 1 else (coordPoint i)⁻¹ ^ topDeg n
  else if i.1.val.1.positive then coordPoint i ^ topDeg n else 1

def rowShift (dual : Bool) : Row n → ℂ
  | .inl (.inl i) => gateShift dual i
  | .inl (.inr i) => if dual then 1 else samplePoint (sampleAt i) ^ topDeg n
  | .inr _ => 1

def rowAdj (dual : Bool) : Row n → ℂ
  | .inl (.inl i) => adjuster dual i.1.val i.2
  | _ => 1

def rowPerm (n : ℕ) (dual : Bool) : Equiv.Perm (Row n) :=
  if dual then Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _) else Equiv.refl _

def colPerm (n : ℕ) (dual : Bool) : Equiv.Perm (Col n) :=
  if dual then reflectedSource (topDeg n) else Equiv.refl _

def pickPlace (dual : Bool) (p : Pick n) : Pick n := p.trans (colPerm n dual).toEmbedding

theorem invert_power {x : ℂ} (hx : x ≠ 0) {j : ℕ} (hj : j ≤ N) :
    x^j = x^N * x⁻¹^(N-j) := by
  rw [inv_pow,← div_eq_mul_inv,eq_div_iff (pow_ne_zero _ hx),← pow_add,Nat.add_sub_of_le hj]

theorem component_mul {R : Type*} [Mul R] (r : Bool) (k : R) (z : R × R) :
    component r (k • z) = k * component r z := by cases r <;> rfl

theorem gate_shifted (dual : Bool) (i : RootIndex n) (q : Col n) :
    (site dual i.1.val i.2)^exponent q * component (side q) (adjustedGate dual i.1.val i.2) =
      gateShift dual i * flatGate i (side (colPerm n dual q)) (exponent (colPerm n dual q)) := by
  have hj : exponent q ≤ topDeg n := Nat.le_of_lt_succ (exponent_lt q)
  have hx := coord_ne i
  cases dual
  · change (coordPoint i)^exponent q * _ = gateShift false i * flatGate i (side q) (exponent q)
    simp only [flatGate,gateShift,Bool.false_eq_true,ite_false]
    split
    · rw [invert_power hx hj,mul_assoc]
    · rw [one_mul]
  · change (coordPoint i)⁻¹^exponent q * _ = gateShift true i *
      flatGate i (side (reflectedSource _ q)) (exponent (reflectedSource _ q))
    rw [adjusted_swap (rootAllowed i),component_mul,reflected_side,reflected_exponent]
    simp only [flatGate,gateShift,ite_true,Nat.sub_sub_self hj]
    split
    · ring
    · rw [invert_power (inv_ne_zero hx) hj,inv_inv]
      ring

theorem samplePoint_ne (i : ℕ) : samplePoint i ≠ 0 :=
  (map_ne_zero_iff _ plusComplex.injective).mpr (goldenX_nonzero i)

theorem samplePoint_norm (i : ℕ) :
    ‖samplePoint i‖ = Real.exp (jetPhiLog*((2*i:ℕ):ℝ)) := by
  change ‖plusComplex (τ^i)‖ = _
  rw [map_pow,norm_pow,show ‖plusComplex τ‖ = _ from plusComplex_tau_norm,← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem conj_test (i : ℕ) (u v : ℤ) (r : Bool) :
    conjugate (component r (testZ i u v)) = component r (testZ i u v) := by
  have h := conj_V i u v
  cases r
  · simp only [component,ite_false,Bool.false_eq_true,testZ,Prod.smul_fst,smul_eq_mul,
      map_mul,map_natCast]
    rw [show conjugate (V i u v).1 = _ from congrArg Prod.fst h]
  · simp only [component,ite_true,testZ,Prod.smul_snd,smul_eq_mul,map_mul,map_natCast]
    rw [show conjugate (V i u v).2 = _ from congrArg Prod.snd h]

theorem sample_shifted (dual : Bool) (i : Grid n) (q : Col n) (u v : ℤ) :
    placeMap dual ((goldenX (sampleAt i))^exponent q * component (side q) (testZ (sampleAt i) u v)) =
      rowShift dual (.inl (.inr i) : Row n) *
        flatSample (sampleAt i) u v (side (colPerm n dual q)) (topDeg n-exponent (colPerm n dual q)) := by
  have hj : exponent q ≤ topDeg n := Nat.le_of_lt_succ (exponent_lt q)
  cases dual
  · simp only [rowShift,colPerm,placeMap,Bool.false_eq_true,ite_false,Equiv.refl_apply,
      map_mul,map_pow,flatSample,samplePoint]
    rw [invert_power (x:=plusComplex (goldenX (sampleAt i))) (samplePoint_ne _) hj,mul_assoc]
  · simp only [rowShift,colPerm,placeMap,ite_true,← complex_comp,RingHom.comp_apply,map_mul,
      map_pow,conj_X,conj_test,map_inv₀,reflected_side,reflected_exponent,Nat.sub_sub_self hj,
      one_mul,flatSample,samplePoint]

theorem flatJet_value (w : PowerSeries GoldenField) (t : ℕ) (r : Bool) (j : ℕ) :
    plusComplex (jetValue w t r j) = flatJet w t r j := by
  unfold jetValue flatJet
  split_ifs <;> simp

theorem flatJet_swap (w w' : PowerSeries GoldenField)
    (h : ∀ k, conjugate (PowerSeries.coeff k w) = PowerSeries.coeff k w')
    (t : ℕ) (r : Bool) (j : ℕ) :
    minusComplex (jetValue w t r j) = flatJet w' t r j := by
  rw [← complex_comp,RingHom.comp_apply,← flatJet_value]
  unfold jetValue
  split_ifs <;> simp [h]

theorem jet_shifted (n : ℕ) (dual : Bool) (u v : ℤ) (a : AnalyticCoord (jetLength n)) (q : Col n) :
    placeEntries n (jetLength n) (topDeg n) u v dual (.inr a) q =
    cleanEntry n u v (rowPerm n dual (.inr a)) (colPerm n dual q) := by
  have hj : exponent q ≤ topDeg n := Nat.le_of_lt_succ (exponent_lt q)
  cases dual <;> rcases a with i|i
  · exact (congrArg plusComplex (basis_zero n u v q i)).trans (flatJet_value ..)
  · exact (congrArg plusComplex (basis_infty n u v q i)).trans (flatJet_value ..)
  · change minusComplex (fieldMatrix n (jetLength n) u v (topDeg n+1) (.inr (.inl i)) q) =
      flatJet plusJet i.val (side (reflectedSource _ q)) (topDeg n-exponent (reflectedSource _ q))
    rw [basis_zero,reflected_side,reflected_exponent,Nat.sub_sub_self hj]
    exact flatJet_swap minusJet plusJet (fun k => by rw [← conjugate_coeff,conj_twice]) _ _ _
  · change minusComplex (fieldMatrix n (jetLength n) u v (topDeg n+1) (.inr (.inr i)) q) =
      flatJet minusJet i.val (side (reflectedSource _ q)) (exponent (reflectedSource _ q))
    rw [basis_infty,reflected_side,reflected_exponent]
    exact flatJet_swap _ _ conjugate_coeff _ _ _

end FibFrame.Gates
