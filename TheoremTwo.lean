module

public import TheoremOne
public import Eventual
public import ApplyThree

@[expose] public section

namespace Multiplicity
open Filter Real
variable {p b e j k E : ℕ} [hp : Fact p.Prime] {α A : ℝ}

omit hp in
theorem err3_pos (ha : 0 < A) (p : ℕ) [Fact p.Prime] : 0 < err3 A (log p) := by
  have := log_prime p
  unfold err3;positivity

theorem three_ready (hα : 0 < α) (ha : 0 < A) (ha' : A = log p*α)
    (h : Prepared p b e E A) (hb : b = p^j)
    (hk : k ∈ polynomialCounts p 3 α (p^e+b)) :
    saving 3 (p^e+b) k ≤ ((e:ℝ)+2*j)/α-b+(1+err3 A (log p)/A) := by
  have he := zero_lt_one.trans_le h.ok.one
  have hL := log_prime p
  have hb0 := h.hb
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb0
  have h0 := err3_pos ha p
  have heq : log b = j*log p := by rw [hb,Nat.cast_pow,log_pow]
  have hE : ((e:ℝ)+2*j)/α = ((e:ℝ)*log p+2*log b)/A := by
    rw [heq,ha'];field_simp
  rw [hE,saving,Nat.cast_add]
  push_cast
  by_cases hk' : k+3+b ≤ p^e+b
  · obtain ⟨y,z,hy,hy',hz⟩ := radius_between p (show A-2/E < A-1/E from
      sub_lt_sub_left (div_lt_div_of_pos_right (by norm_num) he) _)
    have ht := apply_three ha ha' h hk hk' z hz hy.le hy'.le
    have hy0 := (slope_bound ha h.ok.one h.ok.slope hy.le).1
    have hgap := prepared_gap ha h hy.le
    have hu := h.right
    have ht' : (k:ℝ)+3 ≤ ↑(p^e:ℕ) := by exact_mod_cast (show k+3 ≤ p^e by omega)
    have hfin := slope_three ha hL hb1 hy0 hgap h.large
      (by linarith [log_le_sub_one_of_pos (zero_lt_one.trans_le hb1)] :
        (e:ℝ)*log p+2*log b ≤ 2*A*b+log p+2*b)
      (by linarith : 0 ≤ (↑(p^e:ℕ):ℝ)+2*b-k-3) ht
    push_cast at hfin
    field_simp
    linarith
  have h1 : (↑(p^e:ℕ):ℝ) ≤ k+3 := by exact_mod_cast (show p^e ≤ k+3 by omega)
  push_cast at h1
  have h2 : 2*(b:ℝ) ≤ ((e:ℝ)*log p + 2*log b)/A := by
    rw [le_div_iff₀ ha]
    linarith [h.left,log_nonneg hb1]
  linarith [div_pos h0 ha]

theorem second_upper (p : ℕ) [Fact p.Prime] (α : ℝ) (ha : 0 < α) :
    secondUpperPolynomial p α := by
  have hA := mul_pos (log_prime p) ha
  refine ⟨1+err3 (log p*α) (log p)/(log p*α),add_pos one_pos (div_pos (err3_pos hA p) hA),?_⟩
  filter_upwards [prepared_atTop p ha] with j h
  dsimp only at h ⊢
  intro k hk
  exact three_ready ha hA rfl h rfl hk

theorem theorem_two (p : ℕ) [Fact p.Prime] (α : ℝ) : theoremTwo p α :=
  theoremTwo_of_upper p α (second_upper p α)

theorem geometric_two (p : ℕ) [Fact p.Prime] (α : ℝ) (ha : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop,
    let b := p ^ j
    let e := ⌈2 * α * b⌉₊
    let m := p ^ e + b
    ∃ k, IsLeast (geometricCounts p 3 α m) k ∧
      |saving 3 m k - (((e : ℝ) + 2 * j) / α - b)| ≤ C := by
  simp_rw [geometric_counts p 3 ha]
  exact theorem_two p α ha

#print axioms second_upper
#print axioms theorem_two
#print axioms geometric_two
end Multiplicity
