module

public import SortLimit

@[expose] public section

noncomputable section
namespace FibonacciSort
open Filter Topology Finset
open FibonacciPrimary FibonacciSpacing FibonacciSpacing.Numeric

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem numeric_continuum_bound {q : ℝ} (hq0 : 0 ≤ q) (hqM : q ≤ (M:ℝ)) :
    blockValue (H:ℝ) (E:ℝ) (j:ℝ) (g:ℝ) 0 q ((M:ℝ)-q) - q*(Wred:ℝ) ≤
      (M:ℝ)*(-(E:ℝ)-(j:ℝ)+(L:ℝ))-(T:ℝ)-(T₁:ℝ) := by
  have hfg : (g:ℝ)=(f:ℝ)+2*(M:ℝ) := by norm_num [g,f,M,l,r]
  have hgr : (g:ℝ)=1+(r:ℝ) := by norm_num [g,r]
  have hf1 : (f:ℝ) ≤ 1 := by norm_num [f,l]
  have hHE : 0 ≤ (H:ℝ)+(E:ℝ) := by norm_num [H,E]
  have hL : 2*(M:ℝ)*(L:ℝ) =
      (1-(f:ℝ))^2*((E:ℝ)*(1-(1-(f:ℝ))/3)+(j:ℝ)/2)+(r:ℝ)^2*(H:ℝ)*(1+(r:ℝ)/3) := by
    norm_num [L,M,l,r,H,E,j,f]
  have hpM : (p:ℝ) ≤ (M:ℝ) := by exact_mod_cast parameters.2.1.le
  have hCeq : (C:ℝ)=2*(f:ℝ)*((H:ℝ)+(E:ℝ))+(j:ℝ) := by push_cast [C]; ring
  have hC : 0 < (C:ℝ)+(f:ℝ)-3*(M:ℝ) := by exact_mod_cast parameters.2.2.1
  have hp : 2*((C:ℝ)+(f:ℝ))*(p:ℝ) = (f:ℝ)*(M:ℝ)-(Wred:ℝ)+(C:ℝ)*(r:ℝ) := by
    push_cast [p]
    have hn : (C:ℝ)+(f:ℝ) ≠ 0 := by
      have hm : 0 < (M:ℝ) := by exact_mod_cast parameters.2.2.2.2.2.2.2.1
      linarith
    field_simp
  rw [hCeq] at hC hp
  have hh := block_continuum_bound hfg hgr hf1 hHE hL hq0 hqM hpM hC hp
  rw [←hCeq] at hh
  convert hh using 1
  unfold T T₁ loss extra
  push_cast
  ring

def rawSampleScore (n : ℕ) (i : Fin (gridCount n)) (b : Bool) (a : ℕ) : ℝ :=
  let m : ℝ := ((2*(gridStart n+(i:ℕ)):ℕ):ℝ)
  (if b then (H:ℝ)*m^2-((H:ℝ)+(E:ℝ)+(j:ℝ))*(n:ℝ)^2
    else -(E:ℝ)*m^2-(j:ℝ)*(n:ℝ)*m) - (a:ℝ)*m

theorem normalized_sample_score {n : ℕ} (hn : 0 < n) (i : Fin (gridCount n)) (b : Bool) (a : ℕ) :
    rawSampleScore n i b a/(n:ℝ)^3 =
      mesh n*sampleScore (H:ℝ) (E:ℝ) (j:ℝ) (scaledSample n i) b ((a:ℝ)*mesh n) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold rawSampleScore sampleScore scaledSample mesh
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> field_simp

theorem sample_cost_with_cap (cap : ℕ → ℕ)
    (hcap : ∀ᶠ n : ℕ in atTop, gridCount n ≤ cap n ∧ (cap n:ℝ)*mesh n < (C:ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ Q : Fin (gridCount n) → Bool, ∀ Dp : Fin (gridCount n) → ℕ,
      (∀ i, Dp i ≤ cap n) →
      (∀ i k, Q i = Q k → Dp i < cap n → Dp i = Dp k → i = k) →
      (∑ i, rawSampleScore n i (Q i) (Dp i))/(n:ℝ)^3 -
        (typeCount Q:ℝ)/(n:ℝ)*(Wred:ℝ) ≤
          (M:ℝ)*(-(E:ℝ)-(j:ℝ)+(L:ℝ))-(T:ℝ)-(T₁:ℝ)+ε := by
  have hA := uniform_block_estimate lastSample_lim mesh_lim
    (fun n => by unfold mesh; positivity) count_mesh_lim (fun q => numeric_continuum_bound (q:=q)) hε
  filter_upwards [hA,hcap,eventually_gt_atTop (0:ℕ)] with n hn hc hn0 Q Dp hDp hUnique
  have hf : 0 ≤ (f:ℝ) := by norm_num [f,l]
  have hHE : 0 ≤ (H:ℝ)+(E:ℝ) := by norm_num [H,E]
  have hd := mesh_pos hn0
  have hCut : (cap n:ℝ)*mesh n < 2*(f:ℝ)*((H:ℝ)+(E:ℝ))+(j:ℝ) := by
    rw [← show (C:ℝ)=2*(f:ℝ)*((H:ℝ)+(E:ℝ))+(j:ℝ) by push_cast [C]; ring]
    exact hc.2
  obtain ⟨σ,hσ,hS⟩ := sorted_sample_data (scaledSample_mono hn0) hf (scaledSample_lower hn0)
    hHE hd.le hd hCut hc.1 Q Dp hDp hUnique
  have hs' := mul_le_mul_of_nonneg_left hS hd.le
  simp only [mul_sum] at hs'
  have hBlock := sum_monotone_types (H:ℝ) (E:ℝ) (j:ℝ) (lastSample n) (mesh n) hσ
  simp only [←scaledSample_reverse,typeCount_perm] at hBlock
  change (∑ i : Fin (gridCount n), mesh n*sampleScore (H:ℝ) (E:ℝ) (j:ℝ)
    (scaledSample n i) (Q (σ i)) (((univ.filter fun k => i < k ∧ Q (σ k) = Q (σ i)).card:ℝ)*mesh n)) = _
    at hBlock
  rw [hBlock] at hs'
  simp_rw [←normalized_sample_score hn0] at hs'
  rw [← sum_div,weightedBlocks_formula] at hs'
  have hcount : typeCount Q ≤ gridCount n := by
    simpa [typeCount] using card_filter_le (univ : Finset (Fin (gridCount n))) (fun i => Q i = true)
  have hfin := hn _ hcount
  have hnat : (typeCount Q:ℝ)/(n:ℝ)*(Wred:ℝ) = (typeCount Q:ℝ)*mesh n*(Wred:ℝ) := by
    unfold mesh
    ring
  rw [hnat]
  exact (sub_le_sub_right hs' _).trans hfin

theorem verified_sample_cost {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ Q : Fin (gridCount n) → Bool, ∀ Dp : Fin (gridCount n) → ℕ,
      (∀ i, Dp i ≤ gridCount n) →
      (∀ i k, Q i = Q k → Dp i < gridCount n → Dp i = Dp k → i = k) →
      (∑ i, rawSampleScore n i (Q i) (Dp i))/(n:ℝ)^3 -
        (typeCount Q:ℝ)/(n:ℝ)*(Wred:ℝ) ≤
          (M:ℝ)*(-(E:ℝ)-(j:ℝ)+(L:ℝ))-(T:ℝ)-(T₁:ℝ)+ε := by
  apply sample_cost_with_cap gridCount _ hε
  have hMC : (M:ℝ) < (C:ℝ) := by exact_mod_cast parameters.2.2.2.1
  exact (count_mesh_lim.eventually (gt_mem_nhds hMC)).mono fun n h => ⟨le_rfl,h⟩

end FibonacciSort
