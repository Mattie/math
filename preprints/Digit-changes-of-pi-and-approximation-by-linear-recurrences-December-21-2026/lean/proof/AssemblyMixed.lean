import AssemblyApprox
import PrefixFamily

/-! Normalized mixed comparison in Section 8. The statement requires the
estimate only at the precisions actually used in the prefix argument. -/
namespace PiClose
open PiExchange PiMixedExponents Real Filter Finset
noncomputable section

structure MixedTuple (m : ℕ) (a d D : ℝ) where
  b : ℕ
  hb : 2 ≤ b
  p : Fin m → ℤ
  q : Fin m → ℕ
  f : Fin m → ℕ
  n : Fin m → ℕ
  l : Fin m → ℝ
  s : Fin m → ℝ
  num : ∀ i, p i ≠ 0
  den : ∀ i, 2 ≤ q i
  smooth : ∀ i, q i = f i * b ^ n i
  pos : ∀ i, 1 ≤ f i
  cof : ∀ i, log (f i) * (m:ℝ)^2 ≤ log (q i)
  high : ∀ i, (m:ℝ)^2 ≤ weight (q i)
  approx : ∀ i, |π - (p i : ℝ) / q i| ≤ (q i : ℝ) ^ (- exp (l i / √m))
  bounded : ∀ i, 0 ≤ l i ∧ l i ≤ D ∧ 0 ≤ s i ∧ s i ≤ D
  lower : d ≤ mean s
  floor : ∀ i, (1-a) * mean s ≤ s i
  gap : ∀ i j, i < j → s i / √m + prefixGap m ≤ log (weight (q j)) - log (weight (q i))

def MixedComparison : Prop :=
  ∀ a d D ε : ℝ, 0 < a → a < 1/2 → 0 < d → d < D → 0 < ε →
    ∀ᶠ m : ℕ in atTop, ∀ x : MixedTuple m a d D,
      prefixMixed a x.l x.s ≤ -log (1-2*a) + ε

theorem mean_perm {m : ℕ} (x : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    mean (x ∘ σ) = mean x := by
  unfold mean
  rw [show ∑ i, (x ∘ σ) i = ∑ i, x i from Equiv.sum_comp σ x]

theorem mixed_perm {m : ℕ} (a : ℝ) (l s : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    prefixMixed a (l ∘ σ) (s ∘ σ) = prefixMixed a l s := by
  have h (u : Fin m → ℝ) : variance (u ∘ σ) = variance u := by
    unfold variance
    rw [mean_perm]
    exact mean_perm (fun i => (u i - mean u)^2) σ
  unfold prefixMixed
  rw [mean_perm,mean_perm]
  exact congrArg (fun v => a * mean s * (mean l - (1-a) * mean s) - v / 2)
    (h (fun i => l i - s i))

theorem numer_ne_zero {b n y : ℕ} (hb : 2 ≤ b) (hn : 0 < n) (_hy : n < y)
    (h : ∀ k, k < y - n - 2 → digit b (n+k) = digit b (n+1+k)) :
    numer b n ≠ 0 := by
  intro he
  have hq : (2:ℝ) ≤ denom b n := by exact_mod_cast denom_ge hb hn
  have hp : (0:ℝ) < denom b n := by linarith
  have e := agreement b hb n (n+1) (y-n-2) h
  have hh : |(denom b n:ℝ)*π-(numer b n:ℝ)| = |tailAt b n - tailAt b (n+1)| := by
    rw [abs_sub_comm (tailAt b n)]
    congr 1
    unfold denom numer tailAt
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ b)]
    push_cast
    ring
  rw [← hh,he, Int.cast_zero,sub_zero, abs_of_pos (by positivity)] at e
  have hm : 1 ≤ (b:ℝ)^(y-n-2) := one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
  have hd := le_mul_of_one_le_left (by positivity : (0:ℝ) ≤ (denom b n:ℝ)*π) hm
  nlinarith [Real.pi_gt_three]

/-- Restore chronological order on an arbitrary selection. -/
theorem restore_order {m n : ℕ} (e : Fin m ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin m), StrictMono (e ∘ σ) := by
  refine ⟨Tuple.sort e, ?_⟩
  intro i j hij
  exact ((Tuple.monotone_sort e) hij.le).lt_of_ne
    (fun he => hij.ne ((Tuple.sort e).injective (e.injective he)))

theorem apply_mixed_blocks (hc : MixedComparison)
    (a d D ε : ℝ) (ha : 0 < a) (ha' : a < 1/2) (hd : 0 < d) (hD : d < D) (he : 0 < ε) :
    ∃ M : ℕ, ∀ {T : ℝ}, 2 ≤ T → ∀ {m : ℕ}, M ≤ m → (m : ℝ) ≤ T^2 →
      ∀ {b X N : ℕ} (B : Blocks b X N), 2 ≤ b → T^6 ≤ X →
      ∀ (e : Fin m ↪ Fin B.size) (l s : Fin m → ℝ),
      (∀ i, 0 ≤ l i ∧ l i ≤ D ∧ 0 ≤ s i ∧ s i ≤ D) → d ≤ mean s →
      (∀ i, (1-a) * mean s ≤ s i) →
      (∀ i, l i / √m + prefixError 5 T ≤ spanLog (B.start (e i)) (B.stop (e i))) →
      (∀ i, s i / √m + prefixError 5 T + prefixGap m ≤ spanLog (B.start (e i)) (B.stop (e i))) →
      prefixMixed a l s ≤ -log (1-2*a) + ε := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hc a d D ε ha ha' hd hD he)
  refine ⟨M,?_⟩
  intro T hT m hm hm' b X N B hb hx e l s hls hg hf hp hgap
  obtain ⟨σ,hσ⟩ := restore_order e
  let n : Fin m → ℕ := B.start ∘ e ∘ σ
  let y : Fin m → ℕ := B.stop ∘ e ∘ σ
  have hT0 : 0 < T := by linarith
  have h2 : 2 * (m:ℝ)^2 ≤ T^6 := by
    calc
      _ ≤ 2 * (T^2)^2 := by gcongr
      _ ≤ T^2 * (T^2)^2 := by gcongr; nlinarith
      _ = _ := by ring
  have nlo (i : Fin m) : T^6 ≤ (n i:ℝ) :=
    hx.trans (Nat.cast_le.mpr (B.lower _))
  have npos (i : Fin m) : 0 < n i := Nat.cast_pos.mp ((by positivity : 0 < T^6).trans_le (nlo i))
  have nerr (i : Fin m) : 5 / (n i:ℝ) ≤ prefixError 5 T :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (nlo i)
  rw [← mixed_perm a l s σ]
  refine hM m hm {
    b := b, hb := hb, n := n, q := fun i => denom b (n i), p := fun i => numer b (n i),
    f := fun _ => b-1, l := l ∘ σ, s := s ∘ σ,
    num := fun i => numer_ne_zero hb (npos i) (B.longer _) (B.constant _),
    den := fun i => denom_ge hb (npos i), smooth := fun _ => rfl, pos := fun _ => by omega,
    cof := ?_, high := ?_, approx := ?_, bounded := fun i => hls (σ i),
    lower := by rw [mean_perm]; exact hg,
    floor := by rw [mean_perm]; exact fun i => hf (σ i), gap := ?_ }
  · intro i
    rw [log_denom hb]
    have b' : 0 < b-1 := by omega
    have bl := log_le_log (by positivity : (0:ℝ) < (b-1:ℕ))
      (show ((b-1:ℕ):ℝ) ≤ b by exact_mod_cast Nat.sub_le b 1)
    have hi : (m:ℝ)^2 ≤ n i := by linarith [nlo i,sq_nonneg (m:ℝ)]
    apply le_trans _ (le_add_of_nonneg_left (log_natCast_nonneg _))
    rw [mul_comm _ ((m:ℝ)^2)]
    exact mul_le_mul hi bl (log_natCast_nonneg _) (by positivity)
  · intro i
    apply le_trans _ (weight_denom_lower hb _)
    nlinarith [nlo i,log_b_half hb,show (0:ℝ) ≤ n i by positivity]
  · intro i
    apply (block_error hb (npos i) (B.longer _) (B.constant _) _ _ _).le
    · exact one_le_exp_iff.mpr (div_nonneg (hls (σ i)).1 (by positivity))
    · rw [exp_le_exp]
      exact le_sub_iff_add_le.mpr ((add_le_add_right (nerr i) _).trans (hp (σ i)))
  · intro i j hij
    have hy : y i ≤ n j := B.sep _ _ (hσ hij)
    have hi : 0 < y i := (npos i).trans (B.longer _)
    have hlog : log (y i) ≤ log (n j) := log_le_log (by positivity) (Nat.cast_le.mpr hy)
    have he' : 3 / (n i:ℝ) ≤ prefixError 5 T :=
      (div_le_div_of_nonneg_right (by norm_num : (3:ℝ) ≤ 5) (by positivity)).trans (nerr i)
    have ha' : s (σ i) / √m + prefixError 5 T + prefixGap m ≤ log (y i) - log (n i) :=
      hgap (σ i)
    change s (σ i) / √m + prefixGap m ≤ _
    linarith [(weight_error hb (npos i)).2,(weight_error hb (npos j)).1]

#print axioms apply_mixed_blocks
end
end PiClose
