module

public import ExpansionDefs
public import JetSalary

@[expose] public section

open Finset Polynomial
open scoped PowerSeries goldenRatio

namespace FibFrame.Gates

open Thin Packed

noncomputable def positiveSeries : ℂ⟦X⟧ := PowerSeries.map plusComplex plusJet

noncomputable def positivePrefix (K : ℕ) (y : ℂ) (r : Bool) (l : ℕ) : ℂ :=
  freeRow K (fun t => y^t) r l

theorem positivePrefix_left (K : ℕ) (y : ℂ) (l : ℕ) :
    positivePrefix K y false l = if l < K then y^l else 0 := by
  unfold positivePrefix freeRow cEntry flatJet
  simp only [Bool.false_eq_true,ite_false,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_range]

theorem positivePrefix_right (K : ℕ) (y : ℂ) (l : ℕ) :
    positivePrefix K y true l = y^l*(positiveSeries.trunc (K-l)).eval y := by
  have he (k : ℕ) : (positiveSeries.trunc k).eval y =
      ∑ h ∈ range k, positiveSeries.coeff h*y^h := by
    by_cases hz : positiveSeries.trunc k = 0
    · rw [hz,eval_zero]
      symm
      apply sum_eq_zero
      intro h hh
      have h' := congrArg (fun p : ℂ[X] => p.coeff h) hz
      rw [PowerSeries.coeff_trunc,ite_eq_left (mem_range.mp hh),coeff_zero] at h'
      rw [h',zero_mul]
    rw [eval_eq_sum_range' ((natDegree_lt_iff_degree_lt hz).mpr (PowerSeries.degree_trunc_lt _ k))]
    exact sum_congr rfl fun h hh => by rw [PowerSeries.coeff_trunc,ite_eq_left (mem_range.mp hh)]
  rw [he,mul_sum]
  unfold positivePrefix freeRow cEntry flatJet
  simp only [ite_true,← PowerSeries.coeff_map]
  change (∑ t ∈ range K, y^t*(if l ≤ t then positiveSeries.coeff (t-l) else 0)) = _
  rw [← sum_filter_add_sum_filter_not (range K) (fun t => l ≤ t)
    (fun t => y^t*(if l ≤ t then positiveSeries.coeff (t-l) else 0))]
  have hz : ∑ t ∈ (range K).filter (fun t => ¬ l ≤ t), y^t *
      (if l ≤ t then positiveSeries.coeff (t-l) else 0) = 0 := by
    apply sum_eq_zero
    intro t ht
    simp only [ite_eq_right (mem_filter.mp ht).2,mul_zero]
  rw [hz,add_zero]
  refine sum_bij (fun t _ => t-l) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht₀,ht₁⟩ := mem_filter.mp ht
    exact mem_range.mpr (by have := mem_range.mp ht₀; omega)
  · intro t ht v hv he
    have htl := (mem_filter.mp ht).2
    have hvl := (mem_filter.mp hv).2
    omega
  · intro j hj
    have hj' := mem_range.mp hj
    exact ⟨l+j,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,by omega⟩
  · intro t ht
    have hlt := (mem_filter.mp ht).2
    rw [ite_eq_left hlt]
    conv_lhs => rw [← Nat.add_sub_of_le hlt,pow_add,Nat.add_sub_cancel_left]
    ring

theorem freeRow_smul (K : ℕ) (u y : ℂ) (r : Bool) (l : ℕ) :
    freeRow K (fun t => u*y^t) r l = u*positivePrefix K y r l := by
  rw [positivePrefix, freeRow,freeRow,mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc .. 

theorem freeRow_add (K : ℕ) (p q : ℕ → ℂ) (r : Bool) (l : ℕ) :
    freeRow K (fun t => p t+q t) r l = freeRow K p r l+freeRow K q r l := by
  simp only [freeRow,add_mul,sum_add_distrib]

theorem Piece.full_split (P : Piece) (J : ℕ) (Q r : Bool) (l : ℕ) :
    P.full J Q r l =
      (∑ a ∈ range J, P.coeff a*(if Q then bEntry a r l else cEntry (J+a) r l))+
        P.remainder r l := by
  rw [Piece.full,sum_range_succ]
  simp only [Piece.term]
  congr 1
  apply sum_congr rfl
  intro a ha
  rw [ite_eq_right (Nat.ne_of_lt (mem_range.mp ha))]

theorem Piece.full_Q (P : Piece) (J : ℕ) (r : Bool) (l : ℕ) :
    P.full J true r l = (if r then if l < J then P.coeff l else 0 else 0) + P.remainder r l := by
  rw [Piece.full_split]
  simp only [ite_true,bEntry]
  cases r
  · simp only [Bool.false_eq_true,ite_false,mul_zero,sum_const_zero]
  · simp only [ite_true,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_range]

noncomputable def qPiece (J : ℕ) (y : ℂ) (u : ℂ × ℂ) : Piece where
  coeff a := y^a*(u.2-u.1*(positiveSeries.trunc (J-a)).eval y)
  remainder r l := if J ≤ l then y^l*component r u else 0

theorem qPiece_split (J : ℕ) (y : ℂ) (u : ℂ × ℂ) (r : Bool) (l : ℕ) :
    y^l*component r u =
      freeRow J (fun t => u.1*y^t) r l + (qPiece J y u).full J true r l := by
  rw [freeRow_smul,Piece.full_Q]
  cases r
  · rw [positivePrefix_left]
    simp only [qPiece,component,Bool.false_eq_true,ite_false,zero_add]
    by_cases hl : l < J
    · rw [ite_eq_left hl,ite_eq_right (Nat.not_le_of_gt hl),add_zero,mul_comm]
    · rw [ite_eq_right hl,ite_eq_left (Nat.le_of_not_gt hl),mul_zero,zero_add]
  · rw [positivePrefix_right]
    simp only [qPiece,component,ite_true]
    by_cases hl : l < J
    · rw [ite_eq_left hl,ite_eq_right (Nat.not_le_of_gt hl),add_zero]
      ring
    · rw [ite_eq_right hl,ite_eq_left (Nat.le_of_not_gt hl),Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hl),
        PowerSeries.trunc_zero',eval_zero,mul_zero,mul_zero,zero_add,zero_add]

noncomputable def ePiece (J : ℕ) (y E : ℂ) : Piece where
  coeff a := E*y^(J+a)
  remainder r l := E*(y^l*(if r then positiveJetValue y else 1)-positivePrefix (2*J) y r l)

theorem ePiece_split (J : ℕ) (y E : ℂ) (r : Bool) (l : ℕ) :
    E*y^l*(if r then positiveJetValue y else 1) =
      freeRow J (fun t => E*y^t) r l + (ePiece J y E).full J false r l := by
  rw [Piece.full_split,freeRow_smul]
  simp only [Bool.false_eq_true,ite_false,ePiece,mul_assoc,← mul_sum]
  have he : positivePrefix (2*J) y r l =
      positivePrefix J y r l + ∑ a ∈ range J, y^(J+a)*cEntry (J+a) r l := by
    simp only [positivePrefix,freeRow,two_mul,sum_range_add]
  rw [he]
  ring

theorem positiveSeries_geometric :
    ∃ R ≥ 1, ∀ n, ‖PowerSeries.coeff n positiveSeries‖ ≤ R^n := by
  obtain ⟨R,hR,h⟩ := plusJet_geometric
  refine ⟨max 1 R,le_max_left ..,fun n => ?_⟩
  simpa only [positiveSeries,PowerSeries.coeff_map,jetComplex_norm] using
    (h n).trans (pow_le_pow_left₀ hR.le (le_max_right 1 R) n)

end FibFrame.Gates
