module

public import GateCertificate
public import DetSupport
public import NoBase
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.SplittingField.Construction

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass
open scoped goldenRatio
namespace FibFrame.Gates
open Packed

def base (b : Cell) := inclPoly (seed b)
def G (m : Mode) (r : ℕ) := inclPoly (poly m r)
def τ : GoldenField := tau goldenAlpha

theorem τ_ne : τ ≠ 0 := tau_ne goldenAlpha_sq

theorem τ_inj : Function.Injective (fun n : ℤ => τ^n) := by
  intro a b h
  have he := congrArg (fun z => |goldenEmbPlus z|) h
  change |goldenEmbPlus (τ^a)| = |goldenEmbPlus (τ^b)| at he
  rw [map_zpow₀,map_zpow₀,abs_zpow,abs_zpow] at he
  have ht : 1 < |goldenEmbPlus τ| := by
    rw [τ,tau,map_neg,map_pow,goldenEmbPlus_alpha,abs_neg,
      abs_of_nonneg (sq_nonneg φ)]
    nlinarith [Real.one_lt_goldenRatio]
  exact (zpow_right_strictMono₀ ht).injective he

theorem group_dvd {b : Cell} (hb : Window b) :
    ((group (depth b)).map base).prod ∣ X^48-C (uQ^(depth b)) := by
  obtain ⟨h₁,h₂,_⟩ := depth_bounds hb
  have hd := map_dvd inclPoly (group_divides h₁ h₂)
  rw [map_list_prod,List.map_map,map_sub,map_pow,incl_X,incl_C,map_pow] at hd
  exact hd

theorem base_dvd {b : Cell} (hb : Window b) :
    base b ∣ X^48-C (uQ^(depth b)) := by
  apply dvd_trans _ (group_dvd hb)
  exact List.dvd_prod (List.mem_map.mpr ⟨b,mem_group.mpr ⟨mem_catalogue b hb,rfl⟩,rfl⟩)

theorem base_separable {b : Cell} (hb : Window b) : (base b).Separable :=
  (separable_X_pow_sub_C _ (by norm_num : (48:GoldenField) ≠ 0)
    (pow_ne_zero _ uQ_ne)).of_dvd (base_dvd hb)

private theorem pair_dvd {R : Type*} [CommMonoid R] {ι : Type*} {a b : ι}
    (f : ι → R) {l : List ι} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    f a * f b ∣ (l.map f).prod := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    rw [List.map_cons,List.prod_cons]
    rcases List.mem_cons.mp ha with rfl|ha'
    · have hb' := (List.mem_cons.mp hb).resolve_left (Ne.symm hne)
      exact mul_dvd_mul_left _ (List.dvd_prod (List.mem_map.mpr ⟨b,hb',rfl⟩))
    rcases List.mem_cons.mp hb with rfl|hb
    · rw [mul_comm (f a)]
      exact mul_dvd_mul_left _ (List.dvd_prod (List.mem_map.mpr ⟨a,ha',rfl⟩))
    exact (ih ha' hb).mul_left _

theorem base_coprime {b c : Cell} (hb : Window b) (hc : Window c)
    (hd : depth b = depth c) (hne : b ≠ c) : IsCoprime (base b) (base c) := by
  have hp : base b * base c ∣ ((group (depth b)).map base).prod :=
    pair_dvd base (mem_group.mpr ⟨mem_catalogue b hb,rfl⟩)
      (mem_group.mpr ⟨mem_catalogue c hc,hd.symm⟩) hne
  exact ((separable_X_pow_sub_C _ (by norm_num : (48:GoldenField) ≠ 0)
    (pow_ne_zero _ uQ_ne)).of_dvd (hp.trans (group_dvd hb))).isCoprime

theorem repeated_one : base (.onePos,1) = X^2-C uQ := by
  change inclPoly (X^2-C (q^1)) = _
  rw [map_sub,map_pow,incl_X,incl_C,pow_one,uQ]

theorem repeated_two : base (.onePos,2) = X^2-C (uQ^2) := by
  change inclPoly (X^2-C (q^2)) = _
  rw [map_sub,map_pow,incl_X,incl_C,map_pow,uQ]

theorem field_factorization : T.det =
    X^389 * C (goldenAlpha^231) * (catalogue.map base).prod *
      base (.onePos,1) * base (.onePos,2) := by
  have h : inclPoly primitiveMatrix.det =
      inclPoly (X^389*C (alpha^231)*(catalogue.map seed).prod*(X^2-C q)*(X^2-C (q^2))) :=
    congrArg inclPoly det_factorization
  rw [Block.map_det,map_mul,map_mul,map_mul,map_mul,map_pow,incl_X,
    incl_C,map_pow,incl_alpha,map_list_prod,List.map_map,map_sub,map_sub,map_pow inclPoly X 2,
    incl_X,incl_C,incl_C,map_pow goldenOrderIncl q 2] at h
  rw [repeated_one,repeated_two]
  exact h

variable {K : Type*} [CommRing K] [IsDomain K]

omit [IsDomain K] in
theorem root_power {b : Cell} (hb : Window b) (f : GoldenField[X] →+* K)
    (h : f (base b) = 0) : (f X)^48 = f (C (τ^(-(depth b : ℤ)))) := by
  have hv := map_dvd f (base_dvd hb)
  rw [h,zero_dvd_iff,map_sub,map_pow,sub_eq_zero] at hv
  rw [uQ,incl_q] at hv
  rw [zpow_neg,zpow_natCast,← inv_pow]
  exact hv

theorem distinct_base {b c : Cell} (hb : Window b) (hc : Window c)
    (f : GoldenField[X] →+* K) (h₁ : f (base b) = 0) (h₂ : f (base c) = 0) :
    b = c := by
  have h := (root_power hb f h₁).symm.trans (root_power hc f h₂)
  have he := τ_inj ((f.comp C).injective h)
  by_contra hn
  obtain ⟨u,v,hu⟩ := base_coprime hb hc (by omega) hn
  have ha := congrArg f hu
  simp only [map_add,map_mul,h₁,h₂,mul_zero,add_zero,map_one] at ha
  exact zero_ne_one ha

private theorem list_zero (f : GoldenField[X] →+* K) (l : List Cell) :
    f (l.map base).prod = 0 ↔ ∃ b ∈ l, f (base b) = 0 := by
  induction l with
  | nil => simp
  | cons a l ih => simp [map_mul,mul_eq_zero,ih]

theorem det_zero_iff (f : GoldenField[X] →+* K) (hx : f X ≠ 0) :
    f T.det = 0 ↔ ∃ b ∈ catalogue, f (base b) = 0 := by
  have hα : f (C (goldenAlpha^231)) ≠ 0 := by
    exact ((f.comp C).injective.ne (pow_ne_zero 231 goldenAlpha_ne_zero)).trans_eq
      (map_zero (f.comp C))
  rw [field_factorization,map_mul,map_mul,map_mul,map_mul,map_pow]
  simp only [mul_eq_zero, (pow_ne_zero 389 hx),hα,false_or,list_zero]
  refine ⟨?_,fun h => Or.inl (Or.inl h)⟩
  rintro ((h | h) | h)
  · exact h
  · exact ⟨(.onePos,1),by decide +kernel,h⟩
  · exact ⟨(.onePos,2),by decide +kernel,h⟩

end FibFrame.Gates
