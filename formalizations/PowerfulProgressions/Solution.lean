module

public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
open Finset UniqueFactorizationMonoid Real
namespace PowerfulProgressions

namespace Difference

abbrev Fn := ℕ → ℕ → ℤ

/-- Integral homogeneous expressions. Negative degree is allowed only for zero. -/
inductive Form : ℤ → Fn → Prop
  | zero (d : ℤ) : Form d (fun _ _ => 0)
  | const (z : ℤ) : Form 0 (fun _ _ => z)
  | x {d f} : Form d f → Form (d+1) (fun a b => (a : ℤ) * f a b)
  | y {d f} : Form d f → Form (d+1) (fun a b => (b : ℤ) * f a b)
  | sub {d f g} : Form d f → Form d g → Form d (fun a b => f a b - g a b)

variable {d e : ℤ} {f g : Fn}

theorem Form.add (hf : Form d f) (hg : Form d g) : Form d (fun a b => f a b + g a b) := by
  simpa using hf.sub ((Form.zero d).sub hg)

theorem Form.scale (hf : Form d f) (z : ℤ) : Form d (fun a b => z * f a b) := by
  induction hf with
  | zero => simpa using Form.zero _
  | const c => exact Form.const (z*c)
  | x _ ih => simpa only [mul_left_comm z] using ih.x
  | y _ ih => simpa only [mul_left_comm z] using ih.y
  | sub _ _ ih jh => simpa only [mul_sub] using ih.sub jh

theorem Form.mul (hf : Form d f) (hg : Form e g) :
    Form (d+e) (fun a b => f a b * g a b) := by
  induction hf with
  | zero => simp only [zero_mul]; exact Form.zero _
  | const c => simpa using hg.scale c
  | x _ ih => simpa only [mul_assoc, add_right_comm _ 1 e] using ih.x
  | y _ ih => simpa only [mul_assoc, add_right_comm _ 1 e] using ih.y
  | sub _ _ ih jh => simpa only [sub_mul] using ih.sub jh

theorem Form.shift (hf : Form d f) : Form d (fun a b => f (a+b) b) := by
  induction hf with
  | zero => exact Form.zero _
  | const c => exact Form.const c
  | x _ ih => simpa only [Nat.cast_add, add_mul] using ih.x.add ih.y
  | y _ ih => exact ih.y
  | sub _ _ ih jh => exact ih.sub jh

theorem Form.diff (hf : Form d f) :
    ∃ u, Form (d-1) u ∧ ∀ a b, f (a+b) b - f a b = (b : ℤ)*u a b := by
  induction hf with
  | zero => exact ⟨_, Form.zero _, by simp⟩
  | const c => exact ⟨_, Form.zero _, by simp⟩
  | @x n F h ih =>
    obtain ⟨u,hu,he⟩ := ih
    rw [add_sub_cancel_right]
    have hx : Form n (fun a b => (a : ℤ)*u a b) := by simpa using hu.x
    refine ⟨_, hx.add h.shift, ?_⟩
    intro a b
    push_cast
    linear_combination (a : ℤ) * he a b
  | y _ ih =>
    obtain ⟨u,hu,he⟩ := ih
    refine ⟨_, by simpa using hu.y, ?_⟩
    intro a b
    rw [← mul_sub, he]
  | sub _ _ ih jh =>
    obtain ⟨u,hu,he⟩ := ih
    obtain ⟨v,hv,hv'⟩ := jh
    refine ⟨_, hu.sub hv, ?_⟩
    intro a b
    linear_combination he a b - hv' a b

theorem Form.bound (hf : Form d f) :
    ∃ C : ℕ, 0 < C ∧ ∀ a b : ℕ, b ≤ a → (f a b).natAbs ≤ C * a^d.toNat ∧
      (d < 0 → f a b = 0) := by
  induction hf with
  | zero => exact ⟨1, by decide, by simp⟩
  | const c => exact ⟨c.natAbs+1, by omega, by simp⟩
  | @x n F h ih | @y n F h ih =>
    obtain ⟨C,hC,H⟩ := ih
    refine ⟨C, hC, ?_⟩
    intro a b hba
    obtain ⟨hu,hz⟩ := H a b hba
    by_cases hn : n < 0
    · simp [hz hn]
    have eq : (n+1).toNat = n.toNat + 1 := by omega
    simp only [Int.natAbs_mul, Int.natAbs_natCast, eq, pow_succ, ← mul_assoc]
    constructor
    · rw [mul_comm]
      exact Nat.mul_le_mul hu (by omega)
    · intro hneg; omega
  | sub _ _ ih jh =>
    obtain ⟨C,hC,H⟩ := ih
    obtain ⟨D,hD,J⟩ := jh
    refine ⟨C+D, by omega, ?_⟩
    intro a b hba
    rw [add_mul]
    exact ⟨(Int.natAbs_sub_le _ _).trans (Nat.add_le_add (H a b hba).1 (J a b hba).1),
      fun hn => by simp only [(H a b hba).2 hn, (J a b hba).2 hn, sub_self]⟩

inductive Side (n a b e : ℕ) : ℕ → ℕ → Prop
  | single (i : ℕ) (hi : i ≤ n) (he : i % 2 = e) : Side n a b e 1 (a+i*b)
  | mul {D E x y} : Side n a b e D x → Side n a b e E y → Side n a b e (D+E) (x*y)

variable {n a b r D E x y : ℕ}

theorem Side.weaken (h : Side n a b r D x) : Side (n+1) a b r D x := by
  induction h with
  | single i hi he => exact .single i (by omega) he
  | mul _ _ ih jh => exact ih.mul jh

theorem Side.next (h : Side n (a+b) b r D x) : Side (n+1) a b (1-r) D x := by
  induction h with
  | single i hi he =>
    rw [show a+b+i*b = a+(i+1)*b by ring]
    exact .single _ (by omega) (by omega)
  | mul _ _ ih jh => exact ih.mul jh

theorem Side.lower (h : Side n a b r D x) : a^D ≤ x := by
  induction h with
  | single => simp
  | mul _ _ ih jh => rw [pow_add]; exact Nat.mul_le_mul ih jh

theorem Side.prime {p : ℕ} (h : Side n a b r D x) (hp : p.Prime) (hx : p ∣ x) :
    p ∣ ∏ i ∈ range (n+1), (a+i*b) := by
  induction h with
  | single i hi => exact hx.trans (dvd_prod_of_mem (fun j => a+j*b) (mem_range.mpr (by omega : i < n+1)))
  | mul _ _ ih jh => exact (hp.dvd_mul.mp hx).elim ih jh

private theorem gcd_prod (x y z : ℕ) :
    Nat.gcd (x*y) z ∣ Nat.gcd x z * Nat.gcd y z := by
  rw [← Nat.gcd_mul_right]
  apply Nat.dvd_gcd
  · rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _))
  · exact (Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _)

private theorem pair_bound (hc : a.Coprime b) {i j : ℕ} (h : i < j) :
    Nat.gcd (a+i*b) (a+j*b) ≤ j := by
  have hd := Nat.gcd_dvd_left (a+i*b) (a+j*b)
  have hr := Nat.gcd_dvd_right (a+i*b) (a+j*b)
  have hr' := hr.trans (dvd_of_eq (show a+j*b = a+i*b+(j-i)*b by rw [add_assoc, ← add_mul, Nat.add_sub_of_le h.le]))
  have ht := ((Nat.coprime_add_mul_right_left a b i).mpr hc).of_dvd_left hd
  exact (Nat.le_of_dvd (by omega : 0 < j-i)
    (ht.dvd_of_dvd_mul_right ((Nat.dvd_add_right hd).mp hr'))).trans (Nat.sub_le _ _)

private theorem gcd_le_mul {u v z : ℕ} (hz : 0 < z) :
    Nat.gcd (u*v) z ≤ Nat.gcd u z * Nat.gcd v z :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hz)
    (Nat.gcd_pos_of_pos_right _ hz)) (gcd_prod _ _ _)

theorem Side.gcd_bound (ha : 0 < a) (hc : a.Coprime b)
    (h : Side n a b 0 D x) (j : Side n a b 1 E y) :
    Nat.gcd x y ≤ (n+1)^(D*E) := by
  induction h with
  | mul _ _ ih jh =>
    rw [add_mul, pow_add]
    exact (gcd_le_mul ((pow_pos ha _).trans_le j.lower)).trans (Nat.mul_le_mul ih jh)
  | single i hi he =>
    induction j with
    | mul _ _ ih jh =>
      rw [mul_add, pow_add, Nat.gcd_comm]
      rw [Nat.gcd_comm] at ih jh
      exact (gcd_le_mul (by omega)).trans (Nat.mul_le_mul ih jh)
    | single l hl le =>
      simp only [one_mul, pow_one]
      by_cases hil : i < l
      · exact (pair_bound hc hil).trans (by omega)
      rw [Nat.gcd_comm]
      exact (pair_bound hc (by omega : l < i)).trans (by omega)

/-- Alternating products along consecutive offsets, with the residual form
after taking out all n powers of the step. -/
theorem products (n : ℕ) (hn : 1 ≤ n) :
    ∃ (D : ℕ) (A B : ℕ → ℕ → ℕ) (F : Fn), n ≤ D ∧
      Form D (fun a b => (A a b : ℤ)) ∧ Form D (fun a b => (B a b : ℤ)) ∧
      Form ((D : ℤ)-n) F ∧ ∀ a b, Side n a b 0 D (A a b) ∧ Side n a b 1 D (B a b) ∧
        (A a b : ℤ) - B a b = (b : ℤ)^n * F a b := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := Form.const 1
    refine ⟨1, fun a _ => a, fun a b => a+b, fun _ _ => -1, le_rfl, ?_, ?_, ?_, ?_⟩
    · simpa using h.x
    · simpa using h.x.add h.y
    · simpa using Form.const (-1)
    · intro a b
      exact ⟨by simpa using Side.single (n:=1) (a:=a) (b:=b) 0 (by decide) rfl,
        by simpa using Side.single (n:=1) (a:=a) (b:=b) 1 (by decide) rfl, by simp⟩
  | succ n hn ih =>
    obtain ⟨D,A,B,F,hD,hA,hB,hF,H⟩ := ih
    obtain ⟨u,hu,U⟩ := hB.diff
    obtain ⟨v,hv,V⟩ := hF.diff
    refine ⟨D+D, fun a b => A a b * B (a+b) b, fun a b => B a b * A (a+b) b,
      fun a b => F a b*u a b - B a b*v a b, by omega, ?_, ?_, ?_, ?_⟩
    · simpa only [Nat.cast_add, Nat.cast_mul] using hA.mul hB.shift
    · simpa only [Nat.cast_add, Nat.cast_mul] using hB.mul hA.shift
    · have hv' := hB.mul hv
      rw [show (D:ℤ)+(D-n-1) = D-n+(D-1) by ring] at hv'
      rw [show ((↑(D+D) : ℤ)-↑(n+1 : ℕ)) = D-n+(D-1) by push_cast; ring]
      exact (hF.mul hu).sub hv'
    · intro a b
      obtain ⟨ha,hb,h⟩ := H a b
      obtain ⟨hc,hd,j⟩ := H (a+b) b
      refine ⟨ha.weaken.mul hd.next, hb.weaken.mul hc.next, ?_⟩
      simp only [Nat.cast_mul, pow_succ]
      linear_combination (B (a+b) b : ℤ) * h - (B a b : ℤ) * j +
        (b:ℤ)^n * F a b * U a b - (b:ℤ)^n * (B a b:ℤ) * V a b

end Difference
/-- Classical abc over the positive integers in logarithmic form. -/
def ClassicalABC : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x y : ℕ, 0 < x → 0 < y → Nat.Coprime x y →
    log (↑(x+y : ℕ) : ℝ) ≤ (1+ε) * log (radical (x*y*(x+y)) : ℕ) + C

namespace Difference

theorem mono {x y : ℕ} (hx : 0 < x) (h : x ≤ y) : log x ≤ log y :=
  Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h)

theorem nn {x : ℕ} (hx : 0 < x) : 0 ≤ log x :=
  Real.log_nonneg (by exact_mod_cast hx : (1 : ℝ) ≤ x)

theorem times {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    log (↑(x*y : ℕ) : ℝ) = log x + log y := by
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

abbrev gap (x y : ℕ) := ((x : ℤ)-y).natAbs

theorem reduce (abc : ClassicalABC) {δ : ℝ} (hd : 0 < δ) (ht : δ < 1) :
    ∃ C : ℝ, ∀ A B : ℕ, 0 < A → 0 < B →
      (1-δ)*log A ≤ log (radical (A*B*gap A B) : ℕ) + log (Nat.gcd A B) + C := by
  obtain ⟨C,H⟩ := abc δ hd
  have ordered : ∀ A B : ℕ, 0 < A → A ≤ B →
      (1-δ)*log B ≤ log (radical (A*B*gap A B) : ℕ) + log (Nat.gcd A B) + max C 0 := by
    intro A B ha hab
    have hb := ha.trans_le hab
    have hr := nn (Nat.radical_pos (A*B*gap A B))
    rcases hab.eq_or_lt with rfl | h
    · rw [Nat.gcd_self]
      nlinarith [nn ha, le_max_right C 0]
    let g := Nat.gcd A B
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
    let x := A/g
    let z := B/g
    have hx : x*g = A := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hz : z*g = B := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hp : 0 < x := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)) hg
    have hl : x < z := Nat.lt_of_mul_lt_mul_right (by rwa [hx,hz] : x*g < z*g)
    let y := z-x
    have hy : 0 < y := by unfold y; omega
    have he : x+y = z := by unfold y; omega
    have hc : x.Coprime y := Nat.coprime_add_self_right.mp (by
      rw [add_comm, he]; exact Nat.coprime_div_gcd_div_gcd hg)
    have hy' : y*g = gap A B := by
      have hh := hz
      rw [← he, add_mul,hx] at hh
      unfold gap
      omega
    have hm : x*y*(x+y) ∣ A*B*gap A B := by
      rw [he, mul_right_comm x y z]
      exact mul_dvd_mul (mul_dvd_mul ⟨g,hx.symm⟩ ⟨g,hz.symm⟩) ⟨g,hy'.symm⟩
    have hgap : 0 < gap A B := hy' ▸ Nat.mul_pos hy hg
    have hlr := mono (Nat.radical_pos _) (Nat.le_of_dvd (Nat.radical_pos _)
      (radical_dvd_radical hm (by positivity)))
    have h1 := H x y hp hy hc
    rw [he] at h1 hlr
    have hzlog : log B = log z + log g := by
      rw [← times (hp.trans hl) hg, hz]
    have h2 := h1.trans (add_le_add (mul_le_mul_of_nonneg_left hlr (by linarith : 0 ≤ 1+δ))
      (le_max_left C 0))
    change _ ≤ _ + log g + _
    rw [hzlog]
    linarith only [
      mul_le_mul_of_nonneg_left (show 0 ≤ log g + max C 0 from add_nonneg (nn hg) (le_max_right _ _)) hd.le,
      mul_le_mul_of_nonneg_left hr (sq_nonneg δ), mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1-δ)]
  refine ⟨max C 0, ?_⟩
  intro A B ha hb
  rcases le_total A B with hab | hba
  · exact (mul_le_mul_of_nonneg_left (mono ha hab) (by linarith : 0 ≤ 1-δ)).trans (ordered A B ha hab)
  rw [Nat.gcd_comm, mul_comm A B, show gap A B = gap B A by unfold gap; omega]
  exact ordered B A hb hba

theorem support {n a b D A B R M : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hA : Side n a b 0 D A) (hB : Side n a b 1 D B)
    (h : gap A B = b^n * R) (hm : R ≤ M) (hp : 0 < M) :
    radical (A*B*gap A B) ≤ radical (b * ∏ i ∈ range (n+1), (a+i*b)) * M := by
  let P := ∏ i ∈ range (n+1), (a+i*b)
  have hP : 0 < P := Finset.prod_pos (fun _ _ => by omega)
  rw [h]
  by_cases hz : R = 0
  · simp only [hz, mul_zero, radical_zero]
    exact Nat.mul_pos (Nat.radical_pos _) hp
  have hR : 0 < R := Nat.pos_of_ne_zero hz
  have hd : radical (A*B*(b^n*R)) ∣ radical (b*P*R) := by
    rw [Nat.radical_eq_prod_primeFactors, Nat.prod_primeFactors_dvd_iff (Nat.radical_pos _).ne',
      Nat.radical_eq_prod_primeFactors, Nat.primeFactors_prod_primeFactors]
    intro p hpm
    obtain ⟨hpr,hdp,_⟩ := Nat.mem_primeFactors.mp hpm
    refine Nat.mem_primeFactors.mpr ⟨hpr, ?_, by positivity⟩
    simp only [hpr.dvd_mul] at hdp ⊢
    rcases hdp with (hx|hy)|(hu|hv)
    · exact .inl (.inr (hA.prime hpr hx))
    · exact .inl (.inr (hB.prime hpr hy))
    · exact .inl (.inl (hpr.dvd_of_dvd_pow hu))
    · exact .inr hv
  exact (Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _))
    (hd.trans radical_mul_dvd)).trans
      (Nat.mul_le_mul_left _ ((Nat.radical_le_self_iff.mpr hz).trans hm))

/-- Finite differences for consecutive marks, following Bajpai, Bennett and Chan, §4. -/
theorem marked (abc : ClassicalABC) (n : ℕ) (hn : 1 ≤ n)
    (η : ℝ) (hη : 0 < η) (ht : η < 1/4) :
    ∃ C : ℝ, ∀ a b : ℕ, 0 < b → b ≤ a → Nat.Coprime a b →
      ((n : ℝ) - η) * log a ≤
        log (radical (b * ∏ i ∈ range (n+1), (a+i*b)) : ℕ) + C := by
  obtain ⟨D,A,B,F,hD,_,_,hF,H⟩ := products n hn
  obtain ⟨M,hM,J⟩ := hF.bound
  have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hn.trans hD
  have hpos : (0 : ℝ) < D := by linarith
  let δ : ℝ := η / D
  have hd : 0 < δ := div_pos hη hpos
  have hd' : δ < 1 := (div_lt_iff₀ hpos).mpr (by linarith)
  have he : δ * D = η := div_mul_cancel₀ _ hpos.ne'
  obtain ⟨C,T⟩ := reduce abc hd hd'
  refine ⟨log M + log (↑((n+1)^(D*D) : ℕ) : ℝ) + C, ?_⟩
  intro a b hb hba hc
  have ha := hb.trans_le hba
  obtain ⟨hA,hB,eq⟩ := H a b
  have hAp := (pow_pos ha D).trans_le hA.lower
  have hBp := (pow_pos ha D).trans_le hB.lower
  have hgap : gap (A a b) (B a b) = b^n * (F a b).natAbs := by
    unfold gap
    rw [eq, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have hu := (J a b hba).1
  rw [show ((D:ℤ)-n).toNat = D-n by omega] at hu
  have hm := Nat.mul_pos hM (pow_pos ha (D-n))
  have hr := mono (Nat.radical_pos _) (support ha hb hA hB hgap hu hm)
  rw [times (Nat.radical_pos _) hm, times hM (pow_pos ha _), Nat.cast_pow, log_pow,
    Nat.cast_sub hD] at hr
  have hg := mono (Nat.gcd_pos_of_pos_left _ hAp) (hA.gcd_bound ha hc hB)
  have hl := mono (pow_pos ha _) hA.lower
  rw [Nat.cast_pow, log_pow] at hl
  have hx := (mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 1-δ)).trans
    (T _ _ hAp hBp)
  rw [← mul_assoc, sub_mul, one_mul, he] at hx
  linarith only [hx, hg, hr]

end Difference
/-- A block of k powerful positive terms, with positivity supplied separately. -/
def Block (k N d : ℕ) : Prop :=
  ∀ i < k, ∀ p : ℕ, p.Prime → p ∣ N + i*d → p^2 ∣ N + i*d

/-- The fixed marked-line inequality used in (1), with a uniform constant. -/
def MarkedBound (k : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/4 → ∃ C : ℝ, ∀ a b : ℕ,
    0 < b → b ≤ a → a.Coprime b →
    ((k : ℝ) - 1 - η) * Real.log a ≤
      Real.log (radical (b * ∏ i ∈ range k, (a + i*b)) : ℕ) + C

private theorem square_dvd {m z : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p^2 ∣ z) : radical m ^ 2 ∣ z := by
  rw [Nat.radical_eq_prod_primeFactors, ← Finset.prod_pow]
  suffices ∀ s : Finset ℕ, s ⊆ m.primeFactors → (∏ p ∈ s, p^2) ∣ z from
    this _ (Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    intro hs
    have hpm := Nat.mem_primeFactors.mp (hs (Finset.mem_insert_self p s))
    have hss : s ⊆ m.primeFactors := fun _ hq => hs (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (h p hpm.1 hpm.2.1) (ih hss)
    apply Nat.Coprime.pow_left
    apply hpm.1.coprime_iff_not_dvd.mpr
    intro hd
    obtain ⟨q,hq,hpq⟩ := (Nat.prime_iff.mp hpm.1).exists_mem_finset_dvd hd
    have hq' := (Nat.mem_primeFactors.mp (hss hq)).1
    have he := (Nat.prime_dvd_prime_iff_eq hpm.1 hq').mp (hpm.1.dvd_of_dvd_pow hpq)
    exact hp (he.symm ▸ hq)

theorem radical_block {k a b g : ℕ} (hg : 0 < g)
    (h : Block k (g*a) (g*b)) :
    radical (∏ i ∈ range k, (a+i*b)) ^ 2 ∣
      (∏ i ∈ range k, (a+i*b)) * radical g := by
  apply square_dvd
  intro p hp hd
  by_cases hpg : p ∣ g
  · have hpr : p ∣ radical g := by
      rw [Nat.radical_eq_prod_primeFactors]
      exact Finset.dvd_prod_of_mem (fun x => x) (Nat.mem_primeFactors.mpr ⟨hp,hpg,hg.ne'⟩)
    rw [sq]
    exact mul_dvd_mul hd hpr
  obtain ⟨i,hi,hpi⟩ := (Nat.prime_iff.mp hp).exists_mem_finset_dvd hd
  have hi' := h i (mem_range.mp hi) p hp
  rw [show g*a + i*(g*b) = g*(a+i*b) by ring] at hi'
  have h2 := ((hp.coprime_iff_not_dvd.mpr hpg).pow_left 2).dvd_of_dvd_mul_left
    (hi' (dvd_mul_of_dvd_right hpi g))
  exact dvd_mul_of_dvd_left (h2.trans (Finset.dvd_prod_of_mem (fun j => a+j*b) hi)) _

private theorem gcd_power {k N d : ℕ} (hk : 2 ≤ k) (h : Block k N d) :
    radical (N.gcd d) ^ 2 ∣ N.gcd d := by
  apply square_dvd
  intro p hp hd
  have hN := hd.trans (Nat.gcd_dvd_left N d)
  have hD := hd.trans (Nat.gcd_dvd_right N d)
  have h0 : p^2 ∣ N := by simpa using h 0 (by omega) p hp (by simpa using hN)
  have h1 : p^2 ∣ N+d := by
    simpa using h 1 (by omega) p hp (by simpa using Nat.dvd_add hN hD)
  exact Nat.dvd_gcd h0 ((Nat.dvd_add_right h0).mp h1)

open Real

private theorem log_mono {m n : ℕ} (hm : 0 < m) (h : m ≤ n) :
    log m ≤ log n := log_le_log (by positivity) (Nat.cast_le.mpr h)

private theorem log_times {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    log (↑(m*n : ℕ) : ℝ) = log m + log n := by
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]

private theorem log_sq_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m^2 ∣ n) :
    2 * log m ≤ log n := by
  have hh := log_mono (by positivity : 0 < m^2) (Nat.le_of_dvd hn h)
  rw [Nat.cast_pow, log_pow, Nat.cast_ofNat] at hh
  exact hh

private theorem log_rad {k a b g : ℕ} (hk : 0 < k) (hb : 0 < b) (hba : b ≤ a)
    (hg : 0 < g) (hg2 : radical g ^ 2 ∣ g) (h : Block k (g*a) (g*b)) :
    4 * log (radical (b * ∏ i ∈ range k, (a + i*b)) : ℕ) ≤
      4 * log b + 2 * k * (log k + log a) + log g := by
  let P := ∏ i ∈ range k, (a+i*b)
  have ha := hb.trans_le hba
  have hp : 0 < P := Finset.prod_pos fun i _ => by positivity
  have hprod : P ≤ (k*a)^k := by
    calc
      P ≤ ∏ _i ∈ range k, k*a := by
        apply Finset.prod_le_prod
        intro i hi
        have hik := mem_range.mp hi
        calc
          a+i*b ≤ a+i*a := Nat.add_le_add_left (Nat.mul_le_mul_left i hba) _
          _ = (i+1)*a := by ring
          _ ≤ k*a := Nat.mul_le_mul_right a hik
      _ = _ := by simp
  have h1 := log_mono hp hprod
  rw [Nat.cast_pow, log_pow, log_times hk ha] at h1
  have h2 := log_sq_le (Nat.radical_pos P) (Nat.mul_pos hp (Nat.radical_pos g))
    (radical_block hg h)
  rw [log_times hp (Nat.radical_pos g)] at h2
  have h3 := log_sq_le (Nat.radical_pos g) hg hg2
  have h4 := log_mono (Nat.radical_pos (b*P))
    ((Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos b) (Nat.radical_pos P))
      radical_mul_dvd).trans
        (Nat.mul_le_mul_right (radical P) (Nat.radical_le_self_iff.mpr hb.ne')))
  rw [log_times hb (Nat.radical_pos P)] at h4
  change 4 * log (radical (b*P) : ℕ) ≤ _
  linarith only [h1, h2, h3, h4]

/-- Equation (2) in logarithmic form, including the reduced-step term. -/
theorem weighted_spacing {k : ℕ} (hk : 4 ≤ k) (hM : MarkedBound k)
    {η : ℝ} (hη : 0 < η) (ht : η < 1/4) :
    ∃ C : ℝ, ∀ N d : ℕ, 0 < d → d ≤ N → Block k N d →
      (2*(k : ℝ)-4-4*η)*log N + (2*(k : ℝ)-7-4*η)*log (↑(d / N.gcd d : ℕ) : ℝ)
        ≤ (2*(k : ℝ)-3-4*η)*log d + C := by
  obtain ⟨B,hB⟩ := hM η hη ht
  refine ⟨4*B + 2*k*log k, ?_⟩
  intro N d hd hdN h
  let g := N.gcd d
  let a := N / g
  let b := d / g
  have hN := hd.trans_le hdN
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d hN
  have hga : g*a = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N d)
  have hgb : g*b = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right N d)
  have hb : 0 < b := Nat.pos_of_mul_pos_left (hgb.symm ▸ hd : 0 < g*b)
  have hba : b ≤ a := Nat.div_le_div_right hdN
  have h1 := hB a b hb hba (Nat.coprime_div_gcd_div_gcd hg)
  have h2 := log_rad (by omega : 0 < k) hb hba hg (gcd_power (by omega) h)
    (by rwa [hga,hgb])
  have h3 : log N = log g + log a := by
    simpa only [hga] using log_times hg (hb.trans_le hba)
  have h4 : log d = log g + log b := by
    simpa only [hgb] using log_times hg hb
  change _ + _ * log b ≤ _
  rw [h3,h4]
  linarith only [h1,h2]

/-- Spacing lower bound for all lengths k ≥ 4, assuming only the marked-line input. -/
theorem spacing_lower {k : ℕ} (hk : 4 ≤ k) (hM : MarkedBound k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N d : ℕ, 0 < N → 0 < d → Block k N d →
      (N : ℝ) ^ (1 - 1/(2*(k : ℝ)-3) - ε) ≤ C * d := by
  let η := min (ε/4) (1/8)
  have hη : 0 < η := by unfold η; positivity
  have ht : η < 1/4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hηε : 4*η ≤ ε := by linarith [show η ≤ ε/4 from min_le_left _ _]
  obtain ⟨B,hB⟩ := weighted_spacing hk hM hη ht
  let s := 2*(k : ℝ)-3
  have hs : 5 ≤ s := by
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk
    unfold s
    linarith
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < s-4*η := by linarith
  let D := max 0 (B/(s-4*η))
  have hD : 0 ≤ D := le_max_left _ _
  refine ⟨exp D, exp_pos _, ?_⟩
  intro N d hN hd h
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn := log_nonneg hN'
  apply (log_le_log_iff (rpow_pos_of_pos (by positivity) _) (by positivity)).mp
  rw [log_rpow (by positivity), log_mul (exp_pos _).ne' (by positivity), log_exp]
  change (1 - 1/s - ε) * log N ≤ D + log d
  by_cases hle : d ≤ N
  · have hb : 0 < d / N.gcd d := Nat.pos_of_mul_pos_left (by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right N d)]
      exact hd)
    have hb' : (1 : ℝ) ≤ (↑(d / N.gcd d : ℕ) : ℝ) := by exact_mod_cast hb
    have hb0 := mul_nonneg (show 0 ≤ 2*(k : ℝ)-7-4*η by unfold s at hs; linarith)
      (log_nonneg hb')
    have hmain : (s-1-4*η)*log N ≤ (s-4*η)*log d + B := by
      unfold s
      linarith only [hB N d hd hle h, hb0]
    have hBD : B ≤ D*(s-4*η) := (div_le_iff₀ ht0).mp (le_max_right _ _)
    have he : (1-1/s-ε)*(s-4*η) ≤ s-1-4*η := by
      have hfrac : 4*η/s ≤ ε := (div_le_iff₀ hs0).mpr (by nlinarith)
      have hε' : ε ≤ ε*(s-4*η) := by nlinarith
      have hid : (1-1/s-ε)*(s-4*η) = s-1-4*η + 4*η/s - ε*(s-4*η) := by
        field_simp
        ring
      linarith
    apply le_of_mul_le_mul_right _ ht0
    linarith only [mul_le_mul_of_nonneg_right he hn, hmain, hBD]
  · have hNd := log_mono hN (le_of_not_ge hle)
    have hsmall : 1-1/s-ε ≤ 1 := by linarith [one_div_pos.mpr hs0]
    linarith only [mul_le_mul_of_nonneg_right hsmall hn, hNd, hD]

/-- Unbounded first terms, with one constant for the entire family. -/
def Admissible (k : ℕ) (θ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, ∃ N d : ℕ, M < N ∧ 0 < d ∧ Block k N d ∧
    (d : ℝ) ≤ C * (N : ℝ) ^ θ

private theorem pell_pair (M : ℕ) : ∃ x y : ℕ, M < y ∧ x^2 = 8*y^2 + 1 := by
  induction M with
  | zero => exact ⟨3, 1, by decide, by decide⟩
  | succ M ih =>
    obtain ⟨x,y,hy,hxy⟩ := ih
    refine ⟨3*x + 8*y, x + 3*y, by omega, ?_⟩
    nlinarith

private theorem scaled_block {a x y k : ℕ} (ha : a = 8*y^2) (hx : x^2 = a+1) :
    let D := ∏ j ∈ range (k-2), (a+(j+2))
    Block k (a*D^2) (D^2) := by
  intro D i hi p hp hd
  rw [← Nat.add_mul] at hd ⊢
  rcases hp.dvd_mul.mp hd with hpai | hpD
  · by_cases hi0 : i = 0
    · rw [hi0, add_zero, ha] at hpai ⊢
      apply dvd_mul_of_dvd_left
      rcases hp.dvd_mul.mp hpai with h8 | hy
      · have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2^3 by simpa using h8)
        exact dvd_mul_of_dvd_left ((pow_dvd_pow_of_dvd h2 2).trans (by decide : 2^2 ∣ 8)) _
      · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hy) 2) _
    by_cases hi1 : i = 1
    · rw [hi1, ← hx] at hpai ⊢
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hpai) 2) _
    have hm : i-2 ∈ range (k-2) := mem_range.mpr (by omega)
    have hdiv : a+i ∣ D := by
      simpa only [show i-2+2=i by omega] using
        Finset.dvd_prod_of_mem (fun j => a+(j+2)) hm
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hpai.trans hdiv) 2) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hpD) 2) _

/-- The elementary Pell family attains the power exponent without abc. -/
theorem spacing_upper {k : ℕ} (hk : 4 ≤ k) :
    Admissible k (1 - 1/(2*(k : ℝ)-3)) := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : 0 < k := by omega
  refine ⟨k, by positivity, ?_⟩
  intro M
  obtain ⟨x,y,hy,hxy⟩ := pell_pair M
  let a := 8*y^2
  have hMa : M < a := by unfold a; nlinarith
  have ha : 0 < a := by omega
  let D := ∏ j ∈ range (k-2), (a+(j+2))
  have hD : 0 < D := Finset.prod_pos fun j _ => by positivity
  have hd : 0 < D^2 := by positivity
  refine ⟨a*D^2, D^2, hMa.trans_le (Nat.le_mul_of_pos_right a hd), hd,
    scaled_block rfl hxy, ?_⟩
  have hu : D ≤ (k*a)^(k-2) := by
    calc
      D ≤ ∏ _j ∈ range (k-2), k*a := by
        apply Finset.prod_le_prod
        intro j hj
        have hj' := mem_range.mp hj
        calc
          a+(j+2) ≤ a+(j+2)*a := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ ha) _
          _ = (j+3)*a := by ring
          _ ≤ k*a := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by simp
  have hlog := log_mono hD hu
  rw [Nat.cast_pow, log_pow, log_times hkp ha, Nat.cast_sub (by omega : 2 ≤ k),
    Nat.cast_ofNat] at hlog
  have hkn := log_nonneg (show (1 : ℝ) ≤ k by linarith)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_rpow (by positivity),
    log_times ha hd, Nat.cast_pow, log_pow, Nat.cast_ofNat]
  have hs : 0 < 2*(k : ℝ)-3 := by linarith
  field_simp
  linarith

/-- The power exponent is attained and minimal, under the marked-line bound. -/
theorem spacing_exact {k : ℕ} (hk : 4 ≤ k) (hM : MarkedBound k) :
    IsLeast {θ : ℝ | Admissible k θ} (1 - 1/(2*(k : ℝ)-3)) := by
  refine ⟨spacing_upper hk, ?_⟩
  intro θ hθ
  obtain ⟨A,hA,ha⟩ := hθ
  let u := 1 - 1/(2*(k : ℝ)-3)
  change u ≤ θ
  by_contra! hlt
  let ε := (u-θ)/2
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨C,hC,hc⟩ := spacing_lower hk hM ε he
  obtain ⟨M,hM'⟩ := exists_nat_gt (exp ((log C + log A)/ε))
  obtain ⟨N,d,hN,hd,h,hupper⟩ := ha M
  have hn : 0 < N := by omega
  have hn' : (0 : ℝ) < N := by positivity
  have hlow : (N : ℝ) ^ (u-ε) ≤ C * d := hc N d hn hd h
  have hboth := log_le_log (rpow_pos_of_pos hn' _) (hlow.trans
    (mul_le_mul_of_nonneg_left hupper hC.le))
  rw [log_rpow hn', log_mul hC.ne' (by positivity),
      log_mul hA.ne' (by positivity), log_rpow hn'] at hboth
  have hltN := hM'.trans (Nat.cast_lt.mpr hN)
  have hbig := log_lt_log (exp_pos _) hltN
  rw [log_exp, div_lt_iff₀ he] at hbig
  unfold ε at hbig hboth
  linarith only [hbig,hboth]

theorem marked_of_abc {k : ℕ} (hk : 2 ≤ k) (abc : ClassicalABC) : MarkedBound k := by
  cases k with
  | zero => omega
  | succ n =>
    intro η hη ht
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
      Difference.marked abc n (by omega) η hη ht

theorem lower_of_abc {k : ℕ} (hk : 4 ≤ k) (abc : ClassicalABC)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N d : ℕ, 0 < N → 0 < d → Block k N d →
      (N : ℝ) ^ (1 - 1 / (2 * (k : ℝ) - 3) - ε) ≤ C * d := by
  exact spacing_lower hk (marked_of_abc (by omega) abc) ε hε

theorem spacing_of_abc {k : ℕ} (hk : 4 ≤ k) (abc : ClassicalABC) :
    IsLeast {θ : ℝ | Admissible k θ} (1 - 1 / (2 * (k : ℝ) - 3)) := by
  exact spacing_exact hk (marked_of_abc (by omega) abc)

end PowerfulProgressions
