import PiExchangeComplexity.Balance
import PiExchangeComplexity.Conclusions
import PiExchangeComplexity.ContinuousCount
import PiExchangeComplexity.RateLimits
import PiExchangeComplexity.Lag
import PiExchangeComplexity.Recurrence
import PiExchangeComplexity.SelectedBands
import PiExchangeComplexity.MovingWindows

/-! All hypotheses of the interpolation estimate are discharged in these statements.
The radix point precedes the digit indexed by zero. The count of adjacent changes
uses exactly the edges whose endpoints both occur among the first N positions. -/

namespace PiDigits
open Filter Finset Real
open scoped Topology

/-- One constant and one threshold suffice for all integer bases. -/
theorem uniform_changes :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, 2 ≤ b →
      c * (log N ^ (3/2:ℝ) / log (log N)) ≤
        (((range (N-1)).filter fun i =>
          ⌊π * (b:ℝ)^(i+1)⌋₊ % b ≠ ⌊π * (b:ℝ)^(i+1+1)⌋₊ % b).card : ℝ) :=
  PiExchange.theoremD

private theorem bit_filter (s : Finset ℕ) (d : ℕ) :
    (s.filter fun k => PiExchange.digit 2 k = d) =
      (s.filter fun k => ⌊π * (2:ℝ)^(k+1)⌋₊ % 2 = d) := by
  apply filter_congr
  intro k _
  simp [PiExchange.digit]

private theorem lag_eq_filter (s : Finset ℕ) (d : ℕ) :
    (s.filter fun k => PiExchange.digit 2 k = PiExchange.digit 2 (k+d)) =
      (s.filter fun k => ⌊π * (2:ℝ)^(k+1)⌋₊ % 2 = ⌊π * (2:ℝ)^(k+d+1)⌋₊ % 2) := by
  apply filter_congr
  intro k _
  simp [PiExchange.digit]

private theorem lag_ne_filter (s : Finset ℕ) (d : ℕ) :
    (s.filter fun k => PiExchange.digit 2 k ≠ PiExchange.digit 2 (k+d)) =
      (s.filter fun k => ⌊π * (2:ℝ)^(k+1)⌋₊ % 2 ≠ ⌊π * (2:ℝ)^(k+d+1)⌋₊ % 2) := by
  apply filter_congr
  intro k _
  simp [PiExchange.digit]

/-- The guaranteed separate lower bounds on zeros and ones. -/
theorem binary_counts :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, d < 2 →
      c * (log N ^ (3/2:ℝ) / log (log N)) ≤
        (((range N).filter fun k => ⌊π * (2:ℝ)^(k+1)⌋₊ % 2 = d).card : ℝ) := by
  simpa only [bit_filter, PiExchange.F] using PiExchange.piBinaryDigits

/-- The bound on the distance of the empirical mean from 1/2. -/
theorem binary_frequency :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      |(∑ k ∈ range N, ((⌊π * (2:ℝ)^(k+1)⌋₊ % 2 : ℕ):ℝ)) / N - 1/2| ≤
        1/2 - c * (log N ^ (3/2:ℝ) / log (log N)) / N := by
  simpa only [PiExchange.digit, Nat.cast_ofNat, PiExchange.F] using
    PiExchange.binary_frequency_bound PiExchange.tupleExclusion

/-- The preceding right side tends to 1/2, so the result leaves simple normality open. -/
theorem frequency_bound_limit (c : ℝ) :
    Tendsto (fun N : ℕ => 1/2 - c * (log N ^ (3/2:ℝ) / log (log N)) / N)
      atTop (𝓝 (1/2 : ℝ)) :=
  PiExchange.bias_bound_limit c

/-- Count distinct rational values with the reduced denominator, for all precisions. -/
theorem rational_count (ε : ℝ) (hp : 0 < ε) (hle : ε ≤ 1) :
    {x : ℚ | 2 ≤ x.den ∧ |π - (x:ℝ)| ≤ (x.den:ℝ)^(-(2+ε))}.Finite ∧
      ({x : ℚ | 2 ≤ x.den ∧ |π - (x:ℝ)| ≤ (x.den:ℝ)^(-(2+ε))}.ncard : ℝ) ≤
        (32 * (18 + 964*409600) * 12^2) * (1/ε)^3 * log (2/ε)^2 :=
  PiExchange.ordinaryContinuous PiExchange.tupleExclusion ε hp hle

/-- The selected indices may be scattered arbitrarily far into the expansion.
One may ask for the minority bit separately on each band. -/
theorem selected_bands :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ J : ℕ in atTop, ∀ B : Finset ℕ, J ≤ B.card →
      ∀ d : ℕ → ℕ, (∀ j ∈ B, d j < 2) →
        c * ((J:ℝ)^(3/2:ℝ) / log J) ≤
          ((∑ j ∈ B, ((Ico (2^j) (2^(j+1))).filter fun k =>
            ⌊π * (2:ℝ)^(k+1)⌋₊ % 2 = d j).card) : ℕ) := by
  simpa only [bit_filter] using
    PiExchange.selected_binary_bands PiExchange.tupleExclusion

/-- At every remaining scale the assertion holds simultaneously for all windows
starting on that scale, including windows crossing its upper endpoint. -/
theorem moving_windows (M T : ℕ) (hM : 0 < M) (hT : 0 < T) :
    ∃ E : Finset ℕ,
      E.card ≤ 2 * (241 * 409600 * (Nat.clog 2 (18*M*T) + 6)^2 * (36*M*T)^2) ∧
      ∀ j ∉ E, ∀ n L : ℕ, 2^j ≤ n → n < 2*2^j → 2^j ≤ M*L →
        ∀ d : ℕ, d < 2 → T ≤ ((Ico n (n+L)).filter fun k =>
          ⌊π * (2:ℝ)^(k+1)⌋₊ % 2 = d).card := by
  simpa only [bit_filter] using
    PiExchange.binary_windows PiExchange.tupleExclusion M T hM hT

/-- Both signs of the lagged product occur often even when the lag grows. -/
theorem binary_lags :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ N d : ℕ, 0 < d → X₀ ≤ N/d →
      c * (log (N/d : ℕ) ^ (3/2:ℝ) / log (log (N/d : ℕ))) ≤
        (((range (N-d)).filter fun k => ⌊π * (2:ℝ)^(k+1)⌋₊ % 2 =
          ⌊π * (2:ℝ)^(k+d+1)⌋₊ % 2).card : ℝ) ∧
      c * (log (N/d : ℕ) ^ (3/2:ℝ) / log (log (N/d : ℕ))) ≤
        (((range (N-d)).filter fun k => ⌊π * (2:ℝ)^(k+1)⌋₊ % 2 ≠
          ⌊π * (2:ℝ)^(k+d+1)⌋₊ % 2).card : ℝ) := by
  simpa only [PiExchange.lagEqual, PiExchange.lagDifferent, lag_eq_filter,
    lag_ne_filter, PiExchange.F] using PiExchange.binary_lags PiExchange.tupleExclusion

/-- The finite approximation estimate, with actual constants, for written pairs. -/
theorem finite_exclusion (a b : ℕ) (hb : 2 ≤ b) (δ : ℝ) (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (p : Fin (100*(a+6)*(2^(a+6))^2) → ℤ) (q : Fin (100*(a+6)*(2^(a+6))^2) → ℕ)
    (bad : ∀ i, 2 ≤ q i ∧ (∃ c n : ℕ, 1 ≤ c ∧ q i = c * b^n ∧ (c:ℝ) ≤ (q i:ℝ)^δ) ∧
      |π - (p i:ℝ)/q i| ≤ (q i:ℝ)^(-(1+δ+1/((2^a:ℕ):ℝ))))
    (start : ∀ i, (((2^(a+6))^240:ℕ):ℝ) < (⌈log (q i)⌉₊:ℝ))
    (step : ∀ j i, j < i →
      (((2^(a+6))^240:ℕ):ℝ) * (⌈log (q j)⌉₊:ℝ) < (⌈log (q i)⌉₊:ℝ)) :
    False :=
  PiExchange.tupleExclusion a b hb δ hd hu p q bad ⟨start, step⟩

/-- Uniform distance from every word obeying an affine recurrence on its prefix. -/
theorem affine_distance :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ b N d : ℕ, 2 ≤ b → X₀ ≤ N/(d+1) →
      ∀ v : ℕ → Fin b, (∃ m : ℕ, m ≤ d ∧ ∃ z : ℝ, ∃ A : Fin m → ℝ,
        ∀ n : ℕ, n+d < N → ((v (n+m)).val:ℝ) =
          z + ∑ i, A i * ((v (n+i.val)).val:ℝ)) →
      c * (log (N/(d+1) : ℕ) ^ (3/2:ℝ) / log (log (N/(d+1) : ℕ))) ≤
        (((range N).filter fun k => ⌊π * (b:ℝ)^(k+1)⌋₊ % b ≠ (v k).val).card : ℝ) :=
  PiExchange.recurrence_distance PiExchange.tupleExclusion

/-- The ratio of the previous digit-change lower bound to the present one tends to zero. -/
theorem improvement :
    Tendsto (fun N : ℕ => (log N ^ (5/4:ℝ) / log (log N) ^ (3/4:ℝ)) /
      (log N ^ (3/2:ℝ) / log (log N))) atTop (𝓝 0) :=
  PiExchange.earlier_rate_div_F

end PiDigits
