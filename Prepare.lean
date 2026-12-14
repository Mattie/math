module

public import DiskLimit
public import DiskStep

@[expose] public section

namespace Multiplicity
open PowerSeries Filter
open scoped Topology
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {r δ : ℝ}
  {f : PowerSeries K} {k : ℕ}

theorem corrections (hr : 0 < r) (hf : ConvergesOn f r) (hl : Last f r k)
    (hd : 0 < δ) (ht : Tail f r k (δ * weight f r k)) :
    ∃ U : ℕ → PowerSeries K, U 0 = 1 ∧ (∀ n, ConvergesOn (U n) r) ∧
      (∀ n, Bound (U (n+1)-U n) r (δ^(n+1))) ∧
      ∀ n, Tail (f*U n) r k (δ^(n+1)*weight f r k) := by
  let T (n : ℕ) := {P : Polynomial K // Tail (f*(P:PowerSeries K)) r k (δ^(n+1)*weight f r k)}
  have h (n : ℕ) (P : T n) : ∃ Q : T (n+1),
      Bound ((Q.val:PowerSeries K)-(P.val:PowerSeries K)) r (δ^(n+1)) := by
    obtain ⟨Q,hQ,h'⟩ := improve hr hf hl hd ht n P.val P.property
    exact ⟨⟨Q,hQ⟩,h'⟩
  choose step hstep using h
  let base : T 0 := ⟨1, by simpa using ht⟩
  let U (n : ℕ) : T n := Nat.rec (motive := T) base step n
  exact ⟨fun n => ((U n).val:PowerSeries K),by change ((1:Polynomial K):PowerSeries K) = 1; simp,
    fun n => converges_poly hr _, fun n => hstep n (U n),fun n => (U n).property⟩

theorem disk_prepare [CompleteSpace K] (hr : 0 < r) (hf : ConvergesOn f r) (hl : Last f r k) :
    ∃ U : PowerSeries K, ConvergesOn U r ∧ Last U r 0 ∧
      ∃ P : Polynomial K, P.natDegree ≤ k ∧ f*U = (P:PowerSeries K) := by
  obtain ⟨δ,hδ,hd,ht⟩ := tail_gap hf hl
  obtain ⟨V,hV,hc,hs,ht'⟩ := corrections hr hf hl hδ ht
  obtain ⟨U,hU,hu⟩ := disk_limit hr hδ hd hc hs
  have h1 : Last (1:PowerSeries K) r 0 := by simpa using last_pow_C hr (one_ne_zero (α := K)) 0
  have h0 := hu 0
  rw [hV,zero_add,pow_one] at h0
  have hlU : Last U r 0 := by
    simpa using h1.perturb hr h0 (by simpa [weight] using hd)
  refine ⟨U,hU,hlU,trunc (k+1) (f*U), Nat.le_of_lt_succ (natDegree_trunc_lt _ _),?_⟩
  have hlim : Tendsto (fun n : ℕ => δ^(n+1)*weight f r k) atTop (𝓝 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one hδ.le hd).comp
      (tendsto_add_atTop_nat 1)).mul_const (weight f r k))
  ext i
  rw [Polynomial.coeff_coe,coeff_trunc]
  split
  · rfl
  rename_i hi
  have hw : weight (f*U) r i ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards with n
    have h := Bound.mul hl.le (hu n) hr i
    rw [mul_comm (weight f r k),mul_sub] at h
    have h' := (weight_add hr (f*U-f*V n) (f*V n) i).trans (max_le h (ht' n i (by omega)))
    rwa [sub_add_cancel] at h'
  by_contra h
  exact hw.not_gt (mul_pos (norm_pos_iff.mpr h) (pow_pos hr _))

#print axioms disk_prepare
end Multiplicity
