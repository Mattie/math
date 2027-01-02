module

public import ExceptionChain
public import SmallLayers

@[expose] public section

/-! Sharp layer and gap thresholds for genuine powers with a blank upper
half of the low block. Positions are numbered from zero. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap
open Erdos406Runs.Witness Erdos406Runs.Restart

variable {a J e n d : ℕ} {x : ℤ}

/-- In a clean word the magnitude condition is exactly a string of
floor(a/2) leading zeros in its width-a representation. -/
lemma blank_half (hx : Word a x) : x^2 < (3:ℤ)^a ↔ x < 3^((a+1)/2) := by
  let m := (a+1)/2
  constructor
  · intro h
    by_contra! he
    have w := pow_le_pow_left₀ (pos3i m).le he 2
    rw [←pow_mul'] at w
    exact (not_le_of_gt h) ((pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3)
      (by dsimp [m]; omega : a ≤ 2*m)).trans w)
  intro h
  have half := (hx.trim (m:=m) (by dsimp [m]; omega) h).half
  have ht : 4*x^2 < (3:ℤ)^(2*m) := by
    rw [pow_mul']
    nlinarith only [half,hx.nonneg]
  have u := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) (by dsimp [m]; omega : 2*m ≤ a+1)
  rw [pow_succ] at u
  linarith only [ht,u,pos3i a]

/-- This restriction refers only to the first normalized power. -/
def HalfChain (a J n e : ℕ) : Prop :=
  Layer a e ∧ (∀ j ≤ J, CleanTo (height a+n) (actual a e j)) ∧
    lowBlock a e < (3:ℤ)^((a+1)/2)

lemma half_chain_iff :
    HalfChain a J n e ↔ Layer a e ∧ (∀ j ≤ J, CleanTo (height a+n) (actual a e j)) ∧
      (lowBlock a e)^2 < (3:ℤ)^a := by
  have hw (cl : ∀ j ≤ J, CleanTo (height a+n) (actual a e j)) : Word a (lowBlock a e) :=
    shorten (cl 0 (by omega)) (by unfold height; omega)
  exact ⟨fun ⟨he,cl,h⟩ => ⟨he,cl,(blank_half (hw cl)).mpr h⟩,
    fun ⟨he,cl,h⟩ => ⟨he,cl,(blank_half (hw cl)).mp h⟩⟩

lemma second_nontrivial (hd : 1 ≤ d) (h : Second a e d) : lowBlock a e ≠ 1 := by
  intro h1
  have p := one_lt_pow₀ (by decide : (1:ℤ)<3) (by omega : d+1 ≠ 0)
  rw [Second,h1,Int.emod_eq_of_lt (by decide) p] at h
  have := pos3i d
  omega

lemma some_second (ha : 1 ≤ a) (he : Layer a e)
    (cl : ∀ j ≤ J, CleanTo (height a+n) (actual a e j)) (h : lowBlock a e ≠ 1) :
    ∃ d, 1 ≤ d ∧ Second a e d := by
  have cx : Word a (lowBlock a e) := shorten (cl 0 (by omega)) (by unfold height; omega)
  have hx := low_unit ha he cl
  rcases split_power (lowBlock a e-1) a with ⟨v,hv⟩|⟨k,hk,v,hv,hunit⟩
  · have hu : lowBlock a e ≡ 1 [ZMOD (3:ℤ)^a] :=
      Int.modEq_of_dvd ⟨-v,by rw [mul_neg,←hv]; ring⟩
    unfold Int.ModEq at hu
    rw [Int.emod_eq_of_lt cx.nonneg cx.lt,Int.emod_eq_of_lt (by decide)
      (one_lt_pow₀ (by decide : (1:ℤ)<3) (by omega : a ≠ 0))] at hu
    contradiction
  have hpos : 1 ≤ k := by
    by_contra! h'
    rw [show k=0 by omega,pow_zero,one_mul] at hv
    omega
  have ht : 1 < (3:ℤ)^k := one_lt_pow₀ (by decide) (by omega)
  have hv' : lowBlock a e = 1+3^k*v := by omega
  have ht1 := cx.clean k hk
  rw [hv'] at ht1
  have top := high_bit (by decide : (0:ℤ) ≤ 1) ht v 0
  rw [Nat.add_zero,show bit v 0 = v%3 by simp [bit]] at top
  have eq : v ≡ 1 [ZMOD (3:ℤ)^1] := by change v%3 = 1; omega
  have e' : lowBlock a e ≡ 1+3^k [ZMOD (3:ℤ)^(k+1)] := by
    rw [hv',pow_add]
    simpa only [mul_one] using (eq.mul_left' (c:=(3:ℤ)^k)).add_left 1
  refine ⟨k,hpos,?_⟩
  rw [Second,show lowBlock a e%3^(k+1)=(1+3^k)%3^(k+1) from e',
    Int.emod_eq_of_lt (by positivity) (by rw [pow_succ]; omega)]

theorem half_necessary (ha : 1 ≤ a) (hj : 6 ≤ J) (hd : 1 ≤ d)
    (hn : visibility a J ≤ n) (hn' : n ≤ a) (h : HalfChain a J n e) (hs : Second a e d) :
    (a = 5 ∧ d = 1) ∨ (J < d ∧ 2*d+J+1 ≤ a) := by
  obtain ⟨he,cl,b⟩ := half_chain_iff.mp h
  have := second_size hd hs b
  by_cases big : 17 ≤ a
  · exact Or.inr (broad_necessary big hj hn hn' he cl b hd hs)
  have na : n=a := by unfold visibility at hn; omega
  subst n
  obtain ⟨a5,x13⟩ := small_layers (by omega) (by omega) he
    (fun j h => cl j (by omega)) b (second_nontrivial hd hs)
  refine Or.inl ⟨a5,?_⟩
  by_contra! h
  have p : 13 < (3:ℤ)^(d+1) := lt_of_lt_of_le (by decide : (13:ℤ) < 3^3)
    (pow_le_pow_right₀ (by decide) (by omega))
  rw [Second,x13,Int.emod_eq_of_lt (by decide) p] at hs
  rw [show d=2 by omega] at hs
  norm_num at hs

/-- All permitted positions are attained with the full upper width. -/
theorem half_realize (hj : 6 ≤ J) (hn : n ≤ a) (limit : ℕ)
    (h : (a = 5 ∧ d = 1) ∨ (J < d ∧ 2*d+J+1 ≤ a)) :
    ∃ e > limit, HalfChain a J n e ∧ Second a e d := by
  rcases h with ⟨rfl,rfl⟩|⟨hd,hr⟩
  · obtain ⟨he,hx,cl⟩ := exception_chain limit
    refine ⟨exceptionExponent limit,by unfold exceptionExponent; omega,⟨he,?_,?_⟩,?_⟩
    · exact fun j _ => shorten (cl j) (by unfold height; omega)
    · rw [hx]; decide
    · rw [Second,hx]; decide
  obtain ⟨e,h,chain,x⟩ := realize_gap hd (by omega) hr limit
  have lo := (chain_iff_square (by omega) (by omega) (by omega) le_rfl chain.1 chain.2.1).mp chain
  refine ⟨e,h,half_chain_iff.mpr ⟨chain.1,fun j h => shorten (chain.2.1 j h) (by omega),
    lo.trans_le (pow_le_pow_right₀ (by decide) (by omega))⟩,?_⟩
  rw [Second,x,Int.emod_eq_of_lt (by positivity) (by rw [pow_succ]; have := pos3i d; omega)]

/-- Exact gap spectrum for all layers, including the single exceptional pair. -/
theorem half_spectrum (ha : 1 ≤ a) (hj : 6 ≤ J) (hd : 1 ≤ d)
    (hn : visibility a J ≤ n) (hn' : n ≤ a) (limit : ℕ) :
    (∃ e > limit, HalfChain a J n e ∧ Second a e d) ↔
      (a=5 ∧ d=1) ∨ (J < d ∧ 2*d+J+1 ≤ a) :=
  ⟨fun ⟨_,_,h,hs⟩ => half_necessary ha hj hd hn hn' h hs,half_realize hj hn' limit⟩

/-- Seven or more rows. A second one somewhere is possible exactly at this
layer threshold, even when only 2J+4 digits of the upper block are visible. -/
theorem half_threshold (ha : 1 ≤ a) (hj : 6 ≤ J)
    (hn : min a (2*J+4) ≤ n) (hn' : n ≤ a) (limit : ℕ) :
    (∃ e > limit, HalfChain a J n e ∧ lowBlock a e ≠ 1) ↔
      a=5 ∨ 3*J+3 ≤ a := by
  constructor
  · rintro ⟨e,_,h,hx⟩
    by_cases hi : 3*J+3 ≤ a
    · exact Or.inr hi
    obtain ⟨d,hd,hs⟩ := some_second ha h.1 h.2.1 hx
    have := half_necessary ha hj hd (by unfold visibility; omega) hn' h hs
    omega
  · intro good
    have z : ∃ d, 1 ≤ d ∧ ((a=5 ∧ d=1) ∨ (J<d ∧ 2*d+J+1 ≤ a)) := by
      rcases good with h|h
      · exact ⟨1,le_rfl,Or.inl ⟨h,rfl⟩⟩
      · exact ⟨J+1,by omega,Or.inr ⟨by omega,by omega⟩⟩
    obtain ⟨d,hd,ok⟩ := z
    obtain ⟨e,he,h,hs⟩ := half_realize hj hn' limit ok
    exact ⟨e,he,h,second_nontrivial hd hs⟩

end Erdos406Runs.Intervals.Long.Gap
