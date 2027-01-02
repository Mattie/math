module

public import MarkData
public import Fourth
public import TargetDigits

@[expose] public section

/-! Polynomial spacing, including arbitrary guard digits. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

structure MarkPlan (J n G : ℕ) (P : ℤ) where
  I : Finset ℕ
  u : ℕ → ℕ
  d : ℕ → ℕ
  room : 3 * span J n ≤ G
  small : ∀ i ∈ I, 0 < u i ∧ u i < G ∧ 3 * span J n ∣ u i
  inj : Set.InjOn u I
  rule : Hits (insert 0 (I.image u))
  dist : ∀ i ∈ I, d i < n
  target : (∑ i ∈ I, (3:ℤ)^d i) = P

variable {a b c d x y z : ℕ} {U : Finset ℕ}

lemma Hits.subset (h : Hits U) {V : Finset ℕ} (l : V ⊆ U) : Hits V :=
  fun _ ha _ hb _ hc _ hd _ hx _ hy _ hz _ hw =>
    h _ (l ha) _ (l hb) _ (l hc) _ (l hd) _ (l hx) _ (l hy) _ (l hz) _ (l hw)

lemma Hits.scale (h : Hits U) {k : ℕ} (hk : 0 < k) : Hits (U.image (k*·)) := by
  intro a ha b hb c hc d hd x hx y hy z hz w hw eq
  obtain ⟨a,ga,rfl⟩ := mem_image.mp ha
  obtain ⟨b,gb,rfl⟩ := mem_image.mp hb
  obtain ⟨c,gc,rfl⟩ := mem_image.mp hc
  obtain ⟨d,gd,rfl⟩ := mem_image.mp hd
  obtain ⟨x,gx,rfl⟩ := mem_image.mp hx
  obtain ⟨y,gy,rfl⟩ := mem_image.mp hy
  obtain ⟨z,gz,rfl⟩ := mem_image.mp hz
  obtain ⟨w,gw,rfl⟩ := mem_image.mp hw
  simp only [← mul_add] at eq
  rcases h a ga b gb c gc d gd x gx y gy z gz w gw (Nat.eq_of_mul_eq_mul_left hk eq)
    with rfl|rfl|rfl|rfl <;> simp

lemma Hits.sums (h : Hits U) (ha : a ∈ U) (hb : b ∈ U) (hx : x ∈ U) (hy : y ∈ U)
    (eq : a+b = x+y) : (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
  have := h _ ha _ hb _ hx _ hx _ hx _ hy _ hx _ hx (by omega)
  omega

lemma Hits.sorted (h : Hits U) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (ab : a ≤ b) (bc : b ≤ c) (xy : x ≤ y) (yz : y ≤ z)
    (eq : a+b+c=x+y+z) : a=x ∧ b=y ∧ c=z := by
  have := h _ ha _ hb _ hc _ hx _ hx _ hy _ hz _ hx (by omega)
  have := h _ hx _ hy _ hz _ ha _ ha _ hb _ hc _ ha (by omega)
  have := h _ hc _ ha _ hb _ hx _ hx _ hy _ hz _ hx (by omega)
  have := h _ hz _ hx _ hy _ ha _ ha _ hb _ hc _ ha (by omega)
  omega

/-- The only coincidence between translates with different negative marks
is the prescribed collection of repeated triples. -/
lemma Hits.repeated (h : Hits U) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (ab : a ≤ b) (xy : x ≤ y) (eq : a+b+2*z=x+y+2*c) :
    (c=z ∧ a=x ∧ b=y) ∨ (a=c ∧ b=c ∧ x=z ∧ y=z) := by
  by_cases e : c=z
  · have := h.sums ha hb hx hy (by omega)
    omega
  have l := h _ hc _ hc _ hx _ hy _ ha _ hb _ hz _ hz (by omega)
  have r := h _ hz _ hz _ ha _ hb _ hx _ hy _ hc _ hc (by omega)
  rcases (show a=c ∨ b=c by omega) with h1|h1 <;>
    rcases (show x=z ∨ y=z by omega) with h2|h2
  · have := h.sums hb hz hy hc (by omega)
    omega
  · have := h.sums hb hz hx hc (by omega)
    omega
  · have := h.sums ha hz hy hc (by omega)
    omega
  · have := h.sums ha hz hx hc (by omega)
    omega

open Fourth

/-- A common scale independent of the coefficient. The guard may be arbitrary. -/
theorem scaledMarks {n : ℕ} (hn : 0 < n) (J l : ℕ) :
    ∃ G ≤ 3*span J (l+n)*(208*n)^4, ∀ P : ℤ, 0 ≤ P → P < 3^n →
      Nonempty (MarkPlan J (l+n) G (3^l*P)) := by
  obtain ⟨p,prime,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2*n+24) (by omega)
  let : Fact p.Prime := ⟨prime⟩
  let H := 3*span J (l+n)
  have ph : 0 < H := by unfold H span; omega
  let u (i : ℕ) := H * mark p (i+1)
  refine ⟨H*(4*p)^4, Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _),?_⟩
  intro P hP lt
  obtain ⟨I,d,b,r⟩ := shiftedTargets hP lt l
  have small (i : ℕ) (hi : i ∈ I) : i+1 < p := by have := b i hi; omega
  refine ⟨⟨I,u,d,?_,?_,?_,?_,fun i hi => (b i hi).2,r⟩⟩
  · exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  · intro i hi
    have h := small i hi
    exact ⟨Nat.mul_pos ph (by unfold mark; omega),
      Nat.mul_lt_mul_of_pos_left (bound h) ph,dvd_mul_right _ _⟩
  · intro i hi j hj eq
    exact Nat.succ.inj (inj (small i hi) (small j hj) (Nat.eq_of_mul_eq_mul_left ph eq))
  · apply ((hits (p:=p) (by omega)).scale ph).subset
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact mem_image.mpr ⟨mark p 0,mem_image.mpr ⟨0,mem_range.mpr prime.pos,rfl⟩,by simp [mark]⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨_,mem_image.mpr ⟨i+1,mem_range.mpr (small i hi),rfl⟩,rfl⟩

end Erdos406Runs.Intervals
