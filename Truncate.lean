module

public import Perturb
public import Analytic
public import Witness

@[expose] public section

namespace Multiplicity
open PowerSeries Filter

variable {K : Type*} [NormedField K] {r : ℝ} {f : PowerSeries K}
  {F : ℕ → PowerSeries K} {i n : ℕ}

theorem Last.trunc (h : Last f r i) {d : ℕ} (hd : i < d) :
    Last (PowerSeries.trunc d f : PowerSeries K) r i := by
  have e (j : ℕ) : weight (PowerSeries.trunc d f : PowerSeries K) r j =
      if j < d then weight f r j else 0 := by
    simp only [weight,Polynomial.coeff_coe,coeff_trunc]; split <;> simp
  refine ⟨by rw [e,ite_eq_left hd]; exact h.pos, fun j => ?_, fun j hj => ?_⟩
  · rw [e i,ite_eq_left hd,e]
    split
    · exact h.le j
    exact h.pos.le
  rw [e i,ite_eq_left hd,e]
  split
  · exact h.strict j hj
  exact h.pos

theorem truncate_span (G : Fin n → PowerSeries K) (hf : f ∈ Submodule.span K (Set.range G)) (d : ℕ) :
    (trunc d f : PowerSeries K) ∈
      Submodule.span K (Set.range fun i => (trunc d (G i) : PowerSeries K)) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact Submodule.subset_span ⟨i,rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add,Polynomial.coe_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul,Polynomial.coe_smul]
    exact Submodule.smul_mem _ c hx

theorem Approx.last [IsUltrametricDist K] (h : Approx r F f) (hr : 0 < r)
    (hi : Last f r i) : ∀ᶠ d : ℕ in atTop, Last (F d) r i := by
  filter_upwards [h.tends _ (half_pos hi.pos)] with d hd
  simpa only [add_sub_cancel] using hi.perturb hr hd (half_lt_self hi.pos)

def polynomialCounts (p : ℕ) [Fact p.Prime] (n : ℕ) (α : ℝ) (m : ℕ) : Set ℕ :=
  { k | ∃ P : Fin n → Polynomial (PadicComplex p),
    let G := fun i => (P i : PowerSeries (PadicComplex p))
    Last (wr G) ((p:ℝ)^α) k ∧
    ∃ f ∈ Submodule.span (PadicComplex p) (Set.range G), ∃ t ≥ m, Last f 1 t }

theorem polynomial_reduction (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (α : ℝ) (m : ℕ) :
    attainable p n α m = polynomialCounts p n α m := by
  have hr : 0 < (p:ℝ)^α := Real.rpow_pos_of_pos (by exact_mod_cast hp.out.pos) _
  ext k
  constructor
  · rintro ⟨G,_,hc,hw,f,hf,t,ht,hl⟩
    let U := fun d i => (trunc d (G i) : PowerSeries (PadicComplex p))
    have h := Approx.wronskian (U := U) hr (fun i => Approx.truncation (hc i))
    obtain ⟨d,hd,hdt⟩ := ((h.last hr hw).and (eventually_gt_atTop t)).exists
    exact ⟨fun i => trunc d (G i),hd,_,truncate_span G hf d,t,ht,hl.trunc hdt⟩
  · rintro ⟨P,hw,hf⟩
    have hn : wr (fun i => (P i : PowerSeries (PadicComplex p))) ≠ 0 := by
      intro h
      have := hw.pos
      simp [h,weight] at this
    exact ⟨_,wr_independent hn,fun i => converges_poly hr (P i),hw,hf⟩
#print axioms polynomial_reduction
end Multiplicity
