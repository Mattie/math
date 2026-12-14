module

public import Convergence
public import Targets

@[expose] public section

namespace Multiplicity
open Filter PowerSeries

variable {K : Type*} [NormedField K] {r : ℝ} {f g : PowerSeries K} {F G : ℕ → PowerSeries K}

structure Approx (r : ℝ) (F : ℕ → PowerSeries K) (f : PowerSeries K) : Prop where
  conv : ConvergesOn f r
  tends : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Bound (F n - f) r ε

theorem Approx.truncation (hf : ConvergesOn f r) :
    Approx r (fun n => (trunc n f : PowerSeries K)) f := ⟨hf, fun _ h => hf.trunc_error h⟩

theorem Approx.const (hf : ConvergesOn f r) : Approx r (fun _ => f) f := by
  refine ⟨hf, fun ε hε => Eventually.of_forall fun n i => ?_⟩
  simpa [weight] using hε.le

theorem Approx.int (hr : 0 < r) (z : ℤ) : Approx r (fun _ => (z : PowerSeries K)) z := by
  apply Approx.const
  have h := converges_poly hr (z : Polynomial K)
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_intCast] at h
  exact h

variable [IsUltrametricDist K]

theorem Approx.add (hr : 0 < r) (hf : Approx r F f) (hg : Approx r G g) :
    Approx r (fun n => F n + G n) (f+g) := by
  refine ⟨hf.conv.add hg.conv hr, fun ε he => ?_⟩
  filter_upwards [hf.tends ε he, hg.tends ε he] with n h1 h2
  rw [add_sub_add_comm]
  exact h1.add h2 hr

theorem Approx.eventually_bound (hf : Approx r F f) (hr : 0 < r) {a : ℝ}
    (ha : 0 < a) (h : Bound f r a) : ∀ᶠ n in atTop, Bound (F n) r a := by
  filter_upwards [hf.tends a ha] with n hn
  simpa only [sub_add_cancel] using hn.add h hr

theorem Approx.mul (hr : 0 < r) (hf : Approx r F f) (hg : Approx r G g) :
    Approx r (fun n => F n * G n) (f*g) := by
  obtain ⟨a,ha,hf'⟩ := hf.conv.bounded hr
  obtain ⟨b,hb,hg'⟩ := hg.conv.bounded hr
  refine ⟨hf.conv.mul hg.conv hr, fun ε he => ?_⟩
  filter_upwards [hg.eventually_bound hr hb hg', hf.tends _ (div_pos he hb),
    hg.tends _ (div_pos he ha)] with n h h1 h2
  have h3 := h1.mul h hr
  have h4 := hf'.mul h2 hr
  rw [div_mul_cancel₀ _ hb.ne'] at h3
  rw [mul_div_cancel₀ _ ha.ne'] at h4
  rw [show F n * G n - f*g = (F n - f) * G n + f * (G n - g) by ring]
  exact h3.add h4 hr

theorem Approx.deriv (hr : 0 < r) (hf : Approx r F f) :
    Approx r (fun n => derivative (F n)) (derivative f) := by
  refine ⟨hf.conv.deriv hr, fun ε he => ?_⟩
  filter_upwards [hf.tends _ (mul_pos he hr)] with n hn
  rw [← map_sub]
  intro i
  exact le_of_mul_le_mul_right ((weight_deriv hr _ i).trans (hn _)) hr

theorem Approx.sum {ι : Type*} {H : ℕ → ι → PowerSeries K} {h : ι → PowerSeries K}
    (hr : 0 < r) (s : Finset ι) (hs : ∀ i, Approx r (fun n => H n i) (h i)) :
    Approx r (fun n => ∑ i ∈ s, H n i) (∑ i ∈ s, h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Approx.int (K := K) hr 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact Approx.add hr (hs i) ih

theorem Approx.prod {ι : Type*} {H : ℕ → ι → PowerSeries K} {h : ι → PowerSeries K}
    (hr : 0 < r) (s : Finset ι) (hs : ∀ i, Approx r (fun n => H n i) (h i)) :
    Approx r (fun n => ∏ i ∈ s, H n i) (∏ i ∈ s, h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Approx.int (K := K) hr 1)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact Approx.mul hr (hs i) ih

theorem Approx.wronskian {n : ℕ} {U : ℕ → Fin n → PowerSeries K} {u : Fin n → PowerSeries K}
    (hr : 0 < r) (h : ∀ j, Approx r (fun t => U t j) (u j)) :
    Approx r (fun t => wr (U t)) (wr u) := by
  simp only [wr, Matrix.det_apply', Matrix.of_apply]
  apply Approx.sum hr
  intro σ
  apply Approx.mul hr (Approx.int hr _)
  apply Approx.prod hr
  intro i
  generalize (σ i).val = k
  induction k with
  | zero => exact h i
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact Approx.deriv hr ih

end Multiplicity
