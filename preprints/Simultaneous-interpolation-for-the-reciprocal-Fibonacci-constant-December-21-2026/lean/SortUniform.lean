module

public import SortContinuum
public import Mathlib.Topology.Sequences

@[expose] public section

noncomputable section
namespace FibonacciSort
open Filter Topology Finset

theorem uniform_split_estimate {K : ℕ → ℕ} {G δ : ℕ → ℝ} {G₀ M₀ B : ℝ}
    (F : ℝ × ℝ × ℝ × ℝ → ℝ) (hF : Continuous F)
    (hG : Tendsto G atTop (𝓝 G₀))
    (hδ : Tendsto δ atTop (𝓝 0)) (hδ₀ : ∀ n, 0 ≤ δ n)
    (hK : Tendsto (fun n => (K n:ℝ)*δ n) atTop (𝓝 M₀))
    (hLimit : ∀ q, 0 ≤ q → q ≤ M₀ →
      F (G₀,0,q,M₀-q) ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ K n,
      F (G n,δ n,(k:ℝ)*δ n,((K n-k:ℕ):ℝ)*δ n) ≤ B+ε := by
  classical
  by_contra! hbad
  have hb : ∃ᶠ n : ℕ in atTop, ∃ k ≤ K n,
      B+ε < F (G n,δ n,(k:ℝ)*δ n,((K n-k:ℕ):ℝ)*δ n) := by simpa [not_eventually] using hbad
  have hbnd : ∀ᶠ n : ℕ in atTop, (K n:ℝ)*δ n ≤ M₀+1 :=
    (hK.eventually (gt_mem_nhds (by linarith : M₀ < M₀+1))).mono fun n hn => hn.le
  have hbb := hb.and_eventually hbnd
  obtain ⟨ns,hns,hn⟩ := extraction_of_frequently_atTop hbb
  choose k hk hbad' using fun a => (hn a).1
  let P (a : ℕ) := (k a:ℝ)*δ (ns a)
  have hP (a : ℕ) : P a ∈ Set.Icc 0 (M₀+1) := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (hδ₀ _),?_⟩
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hk a) (hδ₀ _)).trans (hn a).2
  obtain ⟨q,hq,φ,hφ,hqLim⟩ := isCompact_Icc.tendsto_subseq hP
  let A := ns ∘ φ
  have hA : Tendsto A atTop atTop := hns.tendsto_atTop.comp hφ.tendsto_atTop
  have hM : Tendsto (fun i => (K (A i):ℝ)*δ (A i)) atTop (𝓝 M₀) := hK.comp hA
  have hqM : q ≤ M₀ := le_of_tendsto_of_tendsto' hqLim hM fun a =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk (φ a)) (hδ₀ _)
  have hL : Tendsto (fun i => ((K (A i)-k (φ i):ℕ):ℝ)*δ (A i)) atTop (𝓝 (M₀-q)) := by
    refine (hM.sub hqLim).congr' (Eventually.of_forall fun i => ?_)
    change (K (A i):ℝ)*δ (A i)-(k (φ i):ℝ)*δ (A i) =
      ((K (A i)-k (φ i):ℕ):ℝ)*δ (A i)
    have hi : k (φ i) ≤ K (A i) := hk (φ i)
    rw [Nat.cast_sub hi,sub_mul]
  have hTuple : Tendsto (fun i => (G (A i),δ (A i),P (φ i),
      ((K (A i)-k (φ i):ℕ):ℝ)*δ (A i))) atTop (𝓝 (G₀,0,q,M₀-q)) :=
    ((hG.comp hA).prodMk_nhds ((hδ.comp hA).prodMk_nhds (hqLim.prodMk_nhds hL)))
  have hs : Tendsto (fun i => F (G (A i),δ (A i),P (φ i),((K (A i)-k (φ i):ℕ):ℝ)*δ (A i))) atTop
      (𝓝 (F (G₀,0,q,M₀-q))) :=
    (hF.tendsto (G₀,0,q,M₀-q)).comp hTuple
  have hge : B+ε ≤ F (G₀,0,q,M₀-q) :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hs fun i => (hbad' (φ i)).le
  exact (not_le_of_gt (lt_add_of_pos_right B hε)) (hge.trans (hLimit q hq.1 hqM))

end FibonacciSort
