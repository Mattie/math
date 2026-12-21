module

public import SortUniform

@[expose] public section

noncomputable section
namespace FibonacciSort
open Filter Topology Finset
open FibonacciSpacing FibonacciSpacing.Numeric FibonacciPrimary

private theorem continuous_block_value (H E j W : ℝ) :
    Continuous (fun y : ℝ × ℝ × ℝ × ℝ =>
      blockValue H E j y.1 y.2.1 y.2.2.1 y.2.2.2-y.2.2.1*W) := by
  unfold blockValue scalarQ scalarE quadBlock blockCost correction
  fun_prop

theorem uniform_block_estimate {K : ℕ → ℕ} {G δ : ℕ → ℝ} {G₀ M₀ H₀ E₀ j₀ W₀ B : ℝ}
    (hG : Tendsto G atTop (𝓝 G₀))
    (hδ : Tendsto δ atTop (𝓝 0)) (hδ₀ : ∀ n, 0 ≤ δ n)
    (hK : Tendsto (fun n => (K n:ℝ)*δ n) atTop (𝓝 M₀))
    (hLimit : ∀ q, 0 ≤ q → q ≤ M₀ →
      blockValue H₀ E₀ j₀ G₀ 0 q (M₀-q)-q*W₀ ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ K n,
      blockValue H₀ E₀ j₀ (G n) (δ n) ((k:ℝ)*δ n) (((K n-k:ℕ):ℝ)*δ n) -
        (k:ℝ)*δ n*W₀ ≤ B+ε := by
  exact uniform_split_estimate
    (fun y => blockValue H₀ E₀ j₀ y.1 y.2.1 y.2.2.1 y.2.2.2-y.2.2.1*W₀)
    (continuous_block_value H₀ E₀ j₀ W₀) hG hδ hδ₀ hK hLimit hε

def mesh (n : ℕ) : ℝ := 1/(n:ℝ)
def lastSample (n : ℕ) : ℝ :=
  2*(gridStart n:ℝ)/(n:ℝ) + 2*((gridCount n:ℝ)-1)/(n:ℝ)
def scaledSample (n : ℕ) (i : Fin (gridCount n)) : ℝ :=
  (2*(gridStart n+(i:ℕ)):ℕ)/(n:ℝ)

theorem mesh_pos {n : ℕ} (hn : 0 < n) : 0 < mesh n := by unfold mesh; positivity

theorem mesh_lim : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat

theorem count_mesh_lim : Tendsto (fun n => (gridCount n:ℝ)*mesh n) atTop (𝓝 (M:ℝ)) := by
  have he : gap/2 = (M:ℝ) := by norm_num [gap,M,g,f,l,r]
  rw [← he]
  simpa only [mesh,div_eq_mul_inv,one_mul] using gridCount_lim

theorem lastSample_lim : Tendsto lastSample atTop (𝓝 (g:ℝ)) := by
  have hFirst : Tendsto (fun n : ℕ => 2*(gridStart n:ℝ)/(n:ℝ)) atTop (𝓝 (f:ℝ)) := by
    have hlim := (tendsto_const_nhds (x:=(f:ℝ))).add (gridOffset_lim.const_mul gap)
    simp only [mul_zero,add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    unfold gridOffset
    have hg := gap_pos.ne'
    field_simp
    ring
  have hsum := hFirst.add ((count_mesh_lim.sub mesh_lim).const_mul 2)
  have he : (f:ℝ)+2*((M:ℝ)-0) = (g:ℝ) := by norm_num [M,f,g,l,r]
  rw [he] at hsum
  refine hsum.congr' (Eventually.of_forall fun n => ?_)
  unfold lastSample mesh
  ring

theorem scaledSample_reverse {n : ℕ} (i : Fin (gridCount n)) :
    scaledSample n i = lastSample n-2*((gridCount n-1-(i:ℕ):ℕ):ℝ)*mesh n := by
  have hi : (i:ℕ)+1 ≤ gridCount n := i.isLt
  have hc : (((gridCount n-1-(i:ℕ):ℕ):ℝ)) = (gridCount n:ℝ)-1-(i:ℝ) := by
    rw [Nat.cast_sub (by omega : (i:ℕ) ≤ gridCount n-1),
      Nat.cast_sub (by omega : 1 ≤ gridCount n),Nat.cast_one]
  unfold scaledSample lastSample mesh
  push_cast
  rw [hc]
  ring

theorem scaledSample_mono {n : ℕ} (hn : 0 < n) : StrictMono (scaledSample n) := by
  intro i k hik
  have hi : (i:ℕ) < (k:ℕ) := hik
  have h : 2*(gridStart n+(i:ℕ)) < 2*(gridStart n+(k:ℕ)) := by omega
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (by exact_mod_cast hn)

theorem scaledSample_lower {n : ℕ} (hn : 0 < n) (i : Fin (gridCount n)) :
    (f:ℝ) ≤ scaledSample n i := by
  unfold scaledSample
  apply (le_div_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))).mpr
  have h : (f:ℝ)*(n:ℝ)/2 ≤ (gridStart n:ℝ) := Nat.le_ceil _
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) (i:ℕ)]

end FibonacciSort
