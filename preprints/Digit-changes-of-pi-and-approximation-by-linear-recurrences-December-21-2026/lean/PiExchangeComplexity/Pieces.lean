import PiExchangeComplexity.Recurrence
import PiExchangeComplexity.TupleExclusion

/-!
# Affine relations between deleted positions

A fresh relation may be chosen on each intact interval. We rebase the
response-polynomial calculation of Recurrence at the start of a good
cell, so no common annihilator for different cells is needed.
-/
namespace PiExchange.PieceWindow
open Finset Filter Real AffineWord
variable {b d l L M : ℕ}

-- Local coefficient estimates as in Recurrence.
private theorem height (hb : 2 ≤ b) (d : ℕ) :
    recurrenceWidth d * (coeffRange b d * b) ≤ b^recurrenceWidth d := by
  have hd : d+1 ≤ b^d := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hb _)
  have five : 5 ≤ b^3 := (by decide : 5 ≤ 2^3).trans (Nat.pow_le_pow_left hb _)
  calc
    _ = 5*(d+1)^2*b^2 := by unfold recurrenceWidth coeffRange; ring
    _ ≤ b^3*(b^d)^2*b^2 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul five (Nat.pow_le_pow_left hd _))
    _ = b^(2*d+5) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold recurrenceWidth; omega)

private theorem mass_small (hb : 2 ≤ b) (hM : L*(M*b) ≤ b^L)
    {f : Fin l → ℤ} (hl : l ≤ L) (hf : ∀ i, |f i| < (M:ℤ)) :
    ∑ i, |f i| ≤ (b:ℤ)^L := by
  have h : l*M ≤ b^L :=
    (Nat.mul_le_mul hl (Nat.le_mul_of_pos_right _ (by omega : 0 < b))).trans hM
  calc
    _ ≤ ∑ _ : Fin l, (M:ℤ) := sum_le_sum fun i _ => (hf i).le
    _ = (l:ℤ)*M := by simp
    _ ≤ _ := by exact_mod_cast h

private theorem value_bound (hb : 2 ≤ b) (hM : L*(M*b) ≤ b^L)
    {f : Fin l → ℤ} (hl : l ≤ L) (hf : ∀ i, |f i| < (M:ℤ)) :
    value b f ≤ (b:ℤ)^(2*L) := by
  calc
    _ ≤ ∑ i, |f i| * (b:ℤ)^L := by
      unfold value
      apply sum_le_sum
      intro i _
      exact mul_le_mul (le_abs_self _) (by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < b) (i.isLt.le.trans hl))
        (by positivity) (abs_nonneg _)
    _ = (∑ i, |f i|) * (b:ℤ)^L := (sum_mul ..).symm
    _ ≤ (b:ℤ)^L * (b:ℤ)^L :=
      mul_le_mul_of_nonneg_right (mass_small hb hM hl hf) (by positivity)
    _ = _ := by rw [← pow_add, two_mul]

private noncomputable def blockTail (b : ℕ) (f : Fin l → ℤ) (n : ℕ) : ℝ :=
  ∑ i, (f i:ℝ) * tailAt b (n+i.val)

private noncomputable def blockFloor (b : ℕ) (f : Fin l → ℤ) (n : ℕ) : ℤ :=
  ∑ i, f i * (⌊π * (b:ℝ)^(n+i.val)⌋₊:ℤ)

private theorem blockTail_eq (b : ℕ) (f : Fin l → ℤ) (n : ℕ) :
    (value b f:ℝ) * (b:ℝ)^n * π - (blockFloor b f n:ℝ) = blockTail b f n := by
  unfold value blockFloor blockTail tailAt
  push_cast
  rw [sum_mul, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

private theorem blockTail_bound (hb : 2 ≤ b) (hM : L*(M*b) ≤ b^L)
    {f : Fin l → ℤ} (hl : l ≤ L) (hf : ∀ i, |f i| < (M:ℤ)) (n : ℕ) :
    |blockTail b f n| ≤ (b:ℝ)^L := by
  unfold blockTail
  refine (abs_sum_le_sum_abs ..).trans ?_
  have bound : ∑ i, |(f i:ℝ)| ≤ (b:ℝ)^L := by
    exact_mod_cast mass_small hb hM hl hf
  refine le_trans ?_ bound
  apply sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (tailAt_bounds ..).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (tailAt_bounds ..).2.le

private theorem shifted (hb : 2 ≤ b) (f : Fin l → ℤ) (v : ℕ → Fin b)
    (n T : ℕ) (zero : ∀ k < T, applyAt f v k = 0)
    (same : ∀ k < T, ∀ i < l, digit b (n+k+i) = (v (k+i)).val) :
    (b:ℝ)^T * blockTail b f n = blockTail b f (n+T) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [pow_succ', mul_assoc, ih (fun k hk => zero k (by omega))
      (fun k hk => same k (by omega)), ← Nat.add_assoc]
    have step : (b:ℝ)*blockTail b f (n+T) =
        blockTail b f (n+T+1) + (applyAt f v T:ℝ) := by
      unfold blockTail applyAt
      push_cast
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [mul_left_comm, tailAt_step b hb, same T (by omega) _ i.isLt,
        show n+T+1+i.val = n+T+i.val+1 by omega]
      ring
    rw [step, zero T (by omega), Int.cast_zero, add_zero]

/-- A window having its own affine equation marks the band. -/
theorem local_mark (hb : 2 ≤ b) (a j n r : ℕ)
    (scale : H a*r = 2^j) (hr : recurrencePadding d < r)
    (hn : 2^j ≤ n) (hn' : n < 2*2^j) {v : ℕ → Fin b}
    (hv : AffineWord v (7*r) d)
    (same : ∀ k < 7*r, digit b (n+k) = (v k).val) : Marked a b (u a) j := by
  have big : 2*recurrenceWidth d+d < r := by
    unfold recurrencePadding at hr
    unfold recurrenceWidth
    omega
  obtain ⟨l,hl,f,pos,hf,zero⟩ := hv.annihilator hb (by omega)
  let L := recurrenceWidth d
  let c := (value b f).toNat
  have ec : (c:ℤ) = value b f := Int.toNat_of_nonneg pos.le
  have low : 1 ≤ c := by omega
  have hi : c ≤ b^r := by
    have hc : (c:ℤ) ≤ (b:ℤ)^(2*L) := ec.le.trans (value_bound hb (height hb d) hl hf)
    exact (by exact_mod_cast hc : c ≤ b^(2*L)).trans
      (Nat.pow_le_pow_right (by omega) (by unfold L; omega))
  apply markOfSmallCofactor a b j n r c (blockFloor b f n) hb scale hn hn' low hi
  have ev : (c:ℝ) = (value b f:ℝ) := by exact_mod_cast ec
  rw [Nat.cast_mul, Nat.cast_pow, ev, blockTail_eq]
  let T := 6*r+L
  have e := shifted hb f v n T
    (fun k hk => zero _ (by unfold T L at hk; omega))
    (fun k hk i hi => by
      rw [Nat.add_assoc]
      exact same _ (by unfold T L at hk; omega))
  have e' : (b:ℝ)^T * |blockTail b f n| ≤ (b:ℝ)^L := by
    rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ (b:ℝ)^T), ← abs_mul, e]
    exact blockTail_bound hb (height hb d) hl hf _
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (b:ℝ)^L)
  rw [mul_one, ← mul_assoc, ← pow_add, add_comm L]
  exact e'

def Intact (b N d : ℕ) (cuts : Finset ℕ) : Prop :=
  ∀ n L : ℕ, n+L ≤ N → (∀ k < L, n+k ∉ cuts) →
    ∃ m : ℕ, m ≤ d ∧ ∃ c : ℝ, ∃ A : Fin m → ℝ, ∀ j : ℕ, j+d < L →
      (digit b (n+(j+m)):ℝ) = c + ∑ i, A i * (digit b (n+(j+i.val)):ℝ)

theorem finite_cuts (ex : Exclusion) (a b N d X : ℕ) (hb : 2 ≤ b)
    (hx : 0 < X) (hN : X*recurrencePadding d ≤ N)
    (cuts : Finset ℕ) (hc : Intact b N d cuts) :
    H a / 7 * (Nat.log 2 X - (a+1) - dim a*ell a) ≤ cuts.card := by
  have inc : ((range N).filter fun n => n ∈ cuts) ⊆ cuts :=
    fun _ h => (mem_filter.mp h).2
  refine le_trans ?_ (card_le_card inc)
  apply finitePaddedCells ex a b N _ X hb (recurrencePadding_pos d) hx hN
  intro j n r scale hr hn hn' fit miss
  let v (k : ℕ) : Fin b := ⟨digit b (n+k), Nat.mod_lt _ (by omega)⟩
  exact local_mark hb a j n r scale hr hn hn' (v := v) (hc n (7*r) fit miss)
    (fun _ _ => rfl)

theorem padded_cuts (ex : Exclusion) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ b N d : ℕ, 2 ≤ b → X₀ ≤ N / recurrencePadding d →
      ∀ cuts : Finset ℕ, Intact b N d cuts → c * F (N / recurrencePadding d) ≤ cuts.card := by
  obtain ⟨c,hc,ev⟩ := optimizePaddedCells
  obtain ⟨X₀,h⟩ := eventually_atTop.mp ev
  refine ⟨c,hc,X₀+1,?_⟩
  intro b N d hb hx cuts hv
  obtain ⟨a,ha⟩ := h (N / recurrencePadding d) (by omega)
  have le := finite_cuts ex a b N d (N / recurrencePadding d) hb
    (by omega) (Nat.div_mul_le_self ..) cuts hv
  exact ha.trans (by exact_mod_cast le)

theorem cuts_lower (ex : Exclusion) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ b N d : ℕ, 2 ≤ b → X₀ ≤ N/(d+1) →
      ∀ cuts : Finset ℕ, Intact b N d cuts → c * F (N/(d+1)) ≤ cuts.card := by
  obtain ⟨c,hc,X₀,h⟩ := padded_cuts ex
  let α : ℝ := 1/2
  have ha : α < 1 := by unfold α; norm_num
  have hp : 0 < (1-α)/2 := by linarith
  have grow : Tendsto (fun X : ℕ => (X:ℝ)^α) atTop atTop :=
    (tendsto_rpow_atTop (by unfold α; norm_num : 0 < α)).comp tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((F_div_power α ha X₀).and (grow.eventually_ge_atTop 11))
  refine ⟨c * ((1-α)/2)^(3/2:ℝ),by positivity,K,?_⟩
  intro b N d hb hx v hv
  obtain ⟨comp,large⟩ := hK _ hx
  obtain ⟨low,le⟩ := comp 11 (by decide) (by norm_num; exact large)
  rw [Nat.div_div_eq_div_mul, mul_comm (d+1) 11] at low le
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left le hc.le).trans (h b N d hb low v hv)

end PiExchange.PieceWindow

namespace PiDigits
open Real Finset

/-- Delete arbitrary positions. If every remaining interval admits its own
affine equation of order at most d, there must be many deleted positions.
The constant and the threshold are uniform in the base and the order. -/
theorem pieces :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ b N d : ℕ, 2 ≤ b → X₀ ≤ N/(d+1) →
      ∀ cuts : Finset ℕ,
        (∀ n L : ℕ, n+L ≤ N → (∀ k < L, n+k ∉ cuts) →
          ∃ m : ℕ, m ≤ d ∧ ∃ c : ℝ, ∃ a : Fin m → ℝ, ∀ j : ℕ, j+d < L →
            ((⌊π * (b:ℝ)^(n+(j+m)+1)⌋₊ % b : ℕ):ℝ) =
              c + ∑ i, a i * ((⌊π * (b:ℝ)^(n+(j+i.val)+1)⌋₊ % b : ℕ):ℝ)) →
        c * (log (N/(d+1):ℕ) ^ (3/2:ℝ) / log (log (N/(d+1):ℕ))) ≤ (cuts.card:ℝ) :=
  PiExchange.PieceWindow.cuts_lower PiExchange.tupleExclusion

#print PiDigits.pieces
#print axioms PiDigits.pieces
#print axioms PiExchange.PieceWindow.local_mark
#print axioms PiExchange.PieceWindow.finite_cuts
end PiDigits
