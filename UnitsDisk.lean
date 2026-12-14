module

public import Prepare
public import RootCount
public import DiskEval

@[expose] public section

namespace Multiplicity
open PowerSeries
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {r : ℝ} {f : PowerSeries K} {k : ℕ}

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem Last.nonzero (h : Last f r k) : f ≠ 0 := by
  intro he
  have := h.pos
  simp [he,weight] at this

theorem prepared_roots [IsAlgClosed K] (hr : 0 < r) (hf : ConvergesOn f r) (hl : Last f r k) :
    ∃ U : PowerSeries K, ConvergesOn U r ∧ Last U r 0 ∧
      ∃ P : Polynomial K, P ≠ 0 ∧ f*U = (P:PowerSeries K) ∧
        (P.roots.filter fun z => ‖z‖ ≤ r).card = k := by
  obtain ⟨U,hU,h0,P,_,he⟩ := disk_prepare hr hf hl
  have hw := hl.mul h0 hr
  rw [he,add_zero] at hw
  have hp : P ≠ 0 := by
    intro h
    exact hw.nonzero (by simp [h])
  exact ⟨U,hU,h0,P,hp,he,(polynomial_roots hr hp).unique hw⟩

theorem disk_inv (hr : 0 < r) (hf : ConvergesOn f r) (hl : Last f r 0) :
    ∃ V : PowerSeries K, ConvergesOn V r ∧ f*V = 1 := by
  obtain ⟨U,hU,h0,P,hd,he⟩ := disk_prepare hr hf hl
  rw [Polynomial.eq_C_of_natDegree_le_zero hd,Polynomial.coe_C] at he
  have ha : P.coeff 0 ≠ 0 := by
    intro h
    exact (hl.mul h0 hr).nonzero (by rw [he,h,map_zero])
  refine ⟨U*C (P.coeff 0)⁻¹,hU.mul ?_ hr,?_⟩
  · simpa using converges_poly hr (Polynomial.C (P.coeff 0)⁻¹)
  rw [← mul_assoc, he,← map_mul,mul_inv_cancel₀ ha,map_one]

theorem no_zeros (hr : 0 < r) (hf : ConvergesOn f r) (hl : Last f r 0) :
    ∀ z : K, ‖z‖ ≤ r → value f z ≠ 0 := by
  obtain ⟨U,hU,he⟩ := disk_inv hr hf hl
  intro z hz h
  have hv := value_mul hf hU hz
  rw [he,h,zero_mul] at hv
  have h1 : value (1:PowerSeries K) z = 1 := by simpa using value_poly (1:Polynomial K) z
  exact one_ne_zero (h1.symm.trans hv)

theorem zero_free_last [IsAlgClosed K] (hr : 0 < r) (hf : ConvergesOn f r)
    (hz : ∀ z : K, ‖z‖ ≤ r → value f z ≠ 0) : Last f r 0 := by
  have hn : f ≠ 0 := by
    intro h
    exact hz 0 (by simpa using hr.le) (by simp [value,h])
  obtain ⟨k,hk⟩ := hf.exists_last hn hr
  obtain ⟨U,hU,h0,P,hp,he,hc⟩ := prepared_roots hr hf hk
  suffices k = 0 by rwa [← this]
  rw [← hc,Multiset.card_eq_zero]
  apply Multiset.eq_zero_of_forall_notMem
  intro z h
  obtain ⟨hzp,hzr⟩ := Multiset.mem_filter.mp h
  have h' := (Polynomial.mem_roots hp).mp hzp
  have hv := value_mul hf hU hzr
  rw [he,value_poly] at hv
  exact (mul_ne_zero (hz z hzr) (no_zeros hr hU h0 z hzr)) (hv.symm.trans h')
end Multiplicity
