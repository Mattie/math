module

public import FibonacciBound.Series

@[expose] public section

/- A finite factorial multiplier. Cut the floor calculation off by its
   positive drift, then use ordinary kernel reduction on the small part. -/
set_option autoImplicit false
open Finset
open scoped goldenRatio
noncomputable section
namespace MeasureScout

def covers (u : ℕ) : Prop :=
    u/24 + u/42 + u/63 + u/84 + u/140 + 1 ≤ u/21 + u/28 + u/72 + u/126 ∨
    u/42 + u/63 + u/84 + u/140 + 1 ≤ u/24 + u/72 + u/126

instance (u : ℕ) : Decidable (covers u) := by unfold covers; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem small_cover : ∀ u : Fin 630, 21 ≤ u.val → covers u.val := by
  decide +kernel

theorem floor_cover (u : ℕ) (hu : 21 ≤ u) : covers u := by
  by_cases hs : u < 630
  · exact small_cover ⟨u,hs⟩ hu
  · right
    omega

private theorem scale_floor {r d : ℕ} (q b : ℕ) (hq : 0 < q) (hqb : 10080 = b*q) :
    10080*r/d/q = b*r/d := by
  rw [Nat.div_div_eq_div_mul, hqb, show b*q*r=b*r*q by ring, Nat.mul_div_mul_right _ _ hq]

def topNine (r : ℕ) := ff (480*r) * ff (360*r) * ff (140*r) * ff (80*r)
def botNine (r : ℕ) := ff (420*r) * ff (240*r) * ff (160*r) * ff (120*r) * ff (72*r)
def nine (r : ℕ) : ℚ := (topNine r : ℚ) / botNine r

/-- Paying for one full prefix factor is sufficient, regardless of the summation index. -/
theorem bills {r k d : ℕ} (hk : k ≤ 420*r) (hd : 0 < d) (hd' : d ≤ 480*r) :
    420*r/d + 240*r/d + 160*r/d + 120*r/d + 72*r/d +
    (360*r/d + (480*r-k)/d + k/d + (420*r-k)/d) + 1 ≤
    480*r/d + 360*r/d + 140*r/d + 80*r/d + ((840*r-k)/d + (420*r)/d) := by
  have hu : 21 ≤ 10080*r/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have h := floor_cover _ hu
  unfold covers at h
  rw [scale_floor 21 480 (by decide) (by decide), scale_floor 24 420 (by decide) (by decide),
      scale_floor 28 360 (by decide) (by decide), scale_floor 42 240 (by decide) (by decide),
      scale_floor 63 160 (by decide) (by decide), scale_floor 72 140 (by decide) (by decide),
      scale_floor 84 120 (by decide) (by decide), scale_floor 126 80 (by decide) (by decide),
      scale_floor 140 72 (by decide) (by decide)] at h
  have x : 420*r/d + (420*r-k)/d ≤ (840*r-k)/d := by
    rw [show 840*r-k = 420*r+(420*r-k) by omega]
    exact Nat.div_add_div_le_add_div
  have y := Nat.div_add_div_le_add_div (x := k) (y := 480*r-k) (z := d)
  rw [Nat.add_sub_of_le (show k ≤ 480*r by omega)] at y
  have a : 360*r/d + (480*r-k)/d ≤ (840*r-k)/d := by
    rw [show 840*r-k = 360*r+(480*r-k) by omega]
    exact Nat.div_add_div_le_add_div
  have b := Nat.div_add_div_le_add_div (x := k) (y := 420*r-k) (z := d)
  rw [Nat.add_sub_of_le hk] at b
  omega


theorem nine_dvd {r k : ℕ} (hk : k ≤ 7*(60*r)) :
    botNine r * bot (60*r) k * pre Nat.fib (480*r) ∣ topNine r * top (60*r) k := by
  have h : k ≤ 420*r := by omega
  have hpre : pre Nat.fib (480*r) =
       ∏ d ∈ Ioc 0 (840*r), step Nat.fib d ^ (if d ≤ 480*r then 1 else 0 : ℕ) := by
    have he : (Ioc 0 (840*r)).filter (· ≤ 480*r) = Ioc 0 (480*r) := by
      ext i
      simp only [mem_filter, mem_Ioc]
      omega
    rw [← step_product, ← he, prod_filter]
    exact prod_congr rfl (fun d _ => by by_cases hh : d ≤ 480*r <;> simp [hh])
  unfold botNine topNine bot top
  rw [show 6*(60*r)=360*r by ring, show 7*(60*r)=420*r by ring,
      show 8*(60*r)=480*r by ring, show 14*(60*r)=840*r by ring, hpre]
  rw [ff_steps (m := 420*r) (N := 840*r) (by omega),
      ff_steps (m := 240*r) (N := 840*r) (by omega),
      ff_steps (m := 160*r) (N := 840*r) (by omega),
      ff_steps (m := 120*r) (N := 840*r) (by omega),
      ff_steps (m := 72*r) (N := 840*r) (by omega),
      ff_steps (m := 360*r) (N := 840*r) (by omega),
      ff_steps (m := 480*r-k) (N := 840*r) (by omega),
      ff_steps (m := k) (N := 840*r) (by omega),
      ff_steps (m := 420*r-k) (N := 840*r) (by omega),
      ff_steps (m := 480*r) (N := 840*r) (by omega),
      ff_steps (m := 140*r) (N := 840*r) (by omega),
      ff_steps (m := 80*r) (N := 840*r) (by omega),
      ff_steps (m := 840*r-k) (N := 840*r) (by omega)]
  simp only [← prod_mul_distrib, ← pow_add]
  refine Finset.prod_dvd_prod_of_dvd _ _ ?_
  intro d hd
  have hd0 := (mem_Ioc.mp hd).1
  apply Nat.pow_dvd_pow
  by_cases H : d ≤ 480*r
  · rw [ite_eq_left H]
    exact bills h hd0 H
  · rw [ite_eq_right H, Nat.div_eq_of_lt (show 420*r < d by omega),
      Nat.div_eq_of_lt (show 240*r < d by omega), Nat.div_eq_of_lt (show 160*r < d by omega),
      Nat.div_eq_of_lt (show 120*r < d by omega), Nat.div_eq_of_lt (show 72*r < d by omega),
      Nat.div_eq_of_lt (show 360*r < d by omega), Nat.div_eq_of_lt (show 480*r-k < d by omega),
      Nat.div_eq_of_lt (show k < d by omega), Nat.div_eq_of_lt (show 420*r-k < d by omega)]
    exact Nat.zero_le _

theorem nine_pos (r : ℕ) : 0 < nine r := by
  have ht : 0 < topNine r := by unfold topNine; repeat' first | apply Nat.mul_pos | apply ff_pos
  have hb : 0 < botNine r := by unfold botNine; repeat' first | apply Nat.mul_pos | apply ff_pos
  exact div_pos (by exact_mod_cast ht) (by exact_mod_cast hb)

theorem nine_weight {r k : ℕ} (hk : k ≤ 7*(60*r)) :
    ∃ w : ℤ, nine r * weight (60*r) k = (pre Nat.fib (480*r) : ℚ) * w := by
  obtain ⟨d,he⟩ := nine_dvd hk
  have hd : |nine r * weight (60*r) k| = (pre Nat.fib (480*r) : ℚ) * d := by
    rw [abs_mul, abs_of_pos (nine_pos _), weight_abs hk, nine, div_mul_div_comm,
      ← Nat.cast_mul, he]
    have hb : (bot (60*r) k : ℚ) ≠ 0 := by exact_mod_cast (bot_pos _ _).ne'
    have hn : (botNine r : ℚ) ≠ 0 := by
      have h : 0 < botNine r := by unfold botNine; repeat' first | apply Nat.mul_pos | apply ff_pos
      exact_mod_cast h.ne'
    simp only [Nat.cast_mul]
    field_simp
  rcases le_total 0 (nine r * weight (60*r) k) with h|h
  · exact ⟨d,by simpa [abs_of_nonneg h] using hd⟩
  · refine ⟨-(d:ℤ), ?_⟩
    rw [abs_of_nonpos h] at hd
    push_cast
    rw [mul_neg, ← hd, neg_neg]

theorem nine_integer (r : ℕ) :
    ∃ A B : ℤ, nine r * coeff (60*r) = A ∧ nine r * finitePart (60*r) = B := by
  unfold coeff finitePart
  rw [mul_sum, mul_sum]
  have hA : ∃ A : ℤ, ∑ k ∈ range (7*(60*r)+1), nine r * weight (60*r) k = A := by
    apply int_sum
    intro k hk
    obtain ⟨w,hw⟩ := nine_weight (Nat.le_of_lt_succ (mem_range.mp hk))
    exact ⟨(pre Nat.fib (480*r) : ℤ) * w, by push_cast; exact hw⟩
  obtain ⟨A,hA⟩ := hA
  refine ⟨A,?_⟩
  simp only [hA,true_and]
  apply int_sum
  intro k hk
  obtain ⟨w,hw⟩ := nine_weight (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [← mul_assoc, hw, mul_sum]
  apply int_sum
  intro j hj
  obtain ⟨hp,hle⟩ := mem_Ioc.mp hj
  obtain ⟨z,hz⟩ := pre_dvd Nat.fib hp (show j ≤ 480*r by omega)
  refine ⟨(z:ℤ)*w,?_⟩
  have hi := (Fpos hp).ne'
  rw [hz, Nat.cast_mul, ← show F j = (Nat.fib j : ℚ) from rfl]
  push_cast
  field_simp


/-- Nine factorials suffice to clear both coefficients with room to beat 2.8734. -/
theorem nine_log (r : ℕ) : lg (nine r) ≤ 53408 * (r:ℝ)^2 + 988*r := by
  have h1 := (lg_ff (480*r)).2
  have h2 := (lg_ff (360*r)).2
  have h3 := (lg_ff (140*r)).2
  have h4 := (lg_ff (80*r)).2
  have h5 := (lg_ff (420*r)).1
  have h6 := (lg_ff (240*r)).1
  have h7 := (lg_ff (160*r)).1
  have h8 := (lg_ff (120*r)).1
  have h9 := (lg_ff (72*r)).1
  unfold nine topNine botNine
  simp only [Nat.cast_mul]
  rw [lg_div (by repeat' first | apply mul_ne_zero | apply cast_pos)
    (by repeat' first | apply mul_ne_zero | apply cast_pos)]
  rw [lg_mul (by repeat' first | apply mul_ne_zero | apply cast_pos) (cast_pos _),
      lg_mul (by repeat' first | apply mul_ne_zero | apply cast_pos) (cast_pos _),
      lg_mul (cast_pos _) (cast_pos _),
      lg_mul (by repeat' first | apply mul_ne_zero | apply cast_pos) (cast_pos _),
      lg_mul (by repeat' first | apply mul_ne_zero | apply cast_pos) (cast_pos _),
      lg_mul (by repeat' first | apply mul_ne_zero | apply cast_pos) (cast_pos _),
      lg_mul (cast_pos _) (cast_pos _)]
  unfold tri at *
  push_cast at h1 h2 h3 h4 h5 h6 h7 h8 h9
  linarith

end MeasureScout
