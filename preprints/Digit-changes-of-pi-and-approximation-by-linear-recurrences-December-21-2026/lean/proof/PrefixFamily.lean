import PrefixWitness
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset Filter
open scoped Topology
open PiMixedExponents

namespace PiClose

noncomputable section

def prefixExtend {n : ℕ} (g : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then g ⟨i, h⟩ else 0

theorem prefixExtend_sum {n : ℕ} (g : Fin n → ℝ) :
    ∑ i ∈ range n, prefixExtend g i = ∑ i, g i := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by simp [prefixExtend, i.isLt]

def prefixGap (m : ℕ) : ℝ := 7 * Real.log ((m : ℝ)+1) / (2 * m)

def prefixError (K T : ℝ) : ℝ := K / T^6

/-- The normalized form of the mixed comparison on arbitrary selected intervals. -/
def PrefixFamilyMixed {ι : Type*} (f : Filter ι) (size : ι → ℝ)
    (n : ι → ℕ) (g : (t : ι) → Fin (n t) → ℝ) (K : ℝ) : Prop :=
  ∀ a d D ε : ℝ, 0 < a → a < 1/2 → 0 < d → d < D → 0 < ε →
    ∃ M : ℕ, ∀ᶠ t in f, ∀ {m : ℕ}, M ≤ m → (m : ℝ) ≤ (size t)^2 →
      ∀ (e : Fin m ↪ Fin (n t)) (l s : Fin m → ℝ),
      (∀ i, 0 ≤ l i ∧ l i ≤ D ∧ 0 ≤ s i ∧ s i ≤ D) → d ≤ mean s →
      (∀ i, (1-a) * mean s ≤ s i) →
      (∀ i, l i / Real.sqrt m + prefixError K (size t) ≤ g t (e i)) →
      (∀ i, s i / Real.sqrt m + prefixError K (size t) + prefixGap m ≤ g t (e i)) →
      prefixMixed a l s ≤ -Real.log (1-2*a) + ε

def PrefixFamilyLengths {ι : Type*} (f : Filter ι) (size : ι → ℝ)
    (n : ι → ℕ) (g : (t : ι) → Fin (n t) → ℝ) : Prop :=
  ∀ᶠ t in f, Antitone (g t) ∧ (∀ i, 0 ≤ g t i ∧ g t i ≤ 2) ∧ ∑ i, g t i = size t

private theorem prefixGap_nonneg (m : ℕ) : 0 ≤ prefixGap m :=
  div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ m by positivity]))) (by positivity)

private theorem prefix_slack {K η : ℝ} (hK : 0 ≤ K) (hη : 0 < η) :
    ∃ M : ℕ, ∀ᶠ T : ℝ in atTop, ∀ m : ℕ, M ≤ m → (m : ℝ) ≤ T^2 →
      0 < m ∧ prefixError K T + prefixGap m ≤ η / Real.sqrt m := by
  have hlo := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).def
    (show 0 < η / 14 by positivity)
  obtain ⟨A, hA⟩ := eventually_atTop.1 hlo
  obtain ⟨M, hM⟩ := exists_nat_gt (max A 1)
  refine ⟨M, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (2*K/η))] with T hT m hm hmt
  have hmR : (1 : ℝ) ≤ m :=
    (le_max_right _ _).trans (hM.le.trans (by exact_mod_cast hm))
  have hm0 : 0 < m := by exact_mod_cast (show 0 < (m : ℝ) by linarith)
  have hms : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hmsq := Real.sq_sqrt (show 0 ≤ (m : ℝ) by positivity)
  have h1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hp : 0 < T := by linarith
  have hts : Real.sqrt (m : ℝ) ≤ T := (Real.sqrt_le_iff).2 ⟨hp.le, hmt⟩
  have he : prefixError K T * Real.sqrt (m : ℝ) ≤ η / 2 := by
    have hpow : T^2 ≤ T^6 := pow_le_pow_right₀ h1 (by norm_num)
    have hKT : K ≤ η / 2 * T := by
      have h := (div_le_iff₀ hη).1 ((le_max_right _ _).trans hT)
      linarith
    unfold prefixError
    calc
      _ ≤ (K / T^6) * T := mul_le_mul_of_nonneg_left hts (by positivity)
      _ ≤ (K / T^2) * T := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hK (by positivity) hpow) hp.le
      _ = K / T := by field_simp
      _ ≤ η / 2 := (div_le_iff₀ hp).2 hKT
  have hlog := hA ((m : ℝ)+1) (by
    have := (le_max_left A 1).trans (hM.le.trans (show (M : ℝ) ≤ m by exact_mod_cast hm))
    linarith)
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ m by positivity]))] at hlog
  have hroots : Real.sqrt ((m : ℝ)+1) ≤ 2 * Real.sqrt m := by
    apply Real.sqrt_le_iff.2
    constructor
    · positivity
    · nlinarith
  have hg : prefixGap m * Real.sqrt (m : ℝ) ≤ η / 2 := by
    have hl := hlog.trans (mul_le_mul_of_nonneg_left hroots (by positivity : 0 ≤ η / 14))
    have hh : prefixGap m * Real.sqrt (m : ℝ) =
        (7/2) * (Real.log ((m : ℝ)+1) / Real.sqrt m) := by
      unfold prefixGap
      field_simp
      rw [hmsq]
      ring
    rw [hh]
    have hh' := (div_le_iff₀ hms).2 (show Real.log ((m : ℝ)+1) ≤ (η/7) * Real.sqrt m by
      convert hl using 1
      ring)
    linarith
  exact ⟨hm0, (le_div_iff₀ hms).2 (by rw [add_mul]; linarith)⟩

private theorem mean_const_prefix {n : ℕ} (hn : 0 < n) (c : ℝ) :
    mean (fun _ : Fin n => c) = c := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp [mean, mul_comm (n : ℝ) c, hn']

private theorem variance_const_prefix {n : ℕ} (hn : 0 < n) (c : ℝ) :
    variance (fun _ : Fin n => c) = 0 := by
  simp [variance, mean_const_prefix hn]

theorem prefix_individual {ι : Type*} {f : Filter ι} {size : ι → ℝ}
    {n : ι → ℕ} {g : (t : ι) → Fin (n t) → ℝ} {K : ℝ}
    (hsize : Tendsto size f atTop) (hK : 0 ≤ K)
    (hG : PrefixFamilyLengths f size n g) (hMix : PrefixFamilyMixed f size n g K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in f, ∀ i : Fin (n t), ((i.val : ℝ)+1) ≤ (size t)^2 →
      g t i ≤ C / Real.sqrt ((i.val : ℝ)+1) := by
  let b := Real.sqrt (9 * (Real.log 3 + 1)) + 1
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨M, hMix'⟩ := hMix (1/3) b (b+1) 1 (by norm_num) (by norm_num)
    hb (by linarith) (by norm_num)
  obtain ⟨N, hN⟩ := prefix_slack hK (η := 1) (by norm_num)
  let C := max (b+1) (2 * Real.sqrt (max M N : ℕ))
  have hC : 0 < C := (show 0 < b+1 by positivity).trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hMix', hsize.eventually hN, hG] with t hM hN hG i hi
  let m := i.val+1
  have hm : (m : ℝ) ≤ (size t)^2 := by simpa [m] using hi
  have hm0 : 0 < m := by dsimp [m]; omega
  have hroot : 0 < Real.sqrt (m : ℝ) := by positivity
  change g t i ≤ C / Real.sqrt ((i.val : ℝ)+1)
  rw [← Nat.cast_succ]
  change g t i ≤ C / Real.sqrt m
  by_cases hlarge : max M N ≤ m
  · have hslack := (hN m ((le_max_right _ _).trans hlarge) hm).2
    by_contra! hbad
    let e : Fin m ↪ Fin (n t) := Fin.castLEEmb (by have := i.isLt; omega)
    have hsel (j : Fin m) : C / Real.sqrt m ≤ g t (e j) :=
      hbad.le.trans (hG.1 (show e j ≤ i by change j.val ≤ i.val; have := j.isLt; omega))
    have hcost : b / Real.sqrt m + prefixError K (size t) + prefixGap m ≤ C / Real.sqrt m := by
      calc
        _ ≤ b / Real.sqrt m + 1 / Real.sqrt m := by linarith
        _ = (b+1) / Real.sqrt m := (add_div _ _ _).symm
        _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) hroot.le
    have hconst := mean_const_prefix hm0 b
    have hupper := hM ((le_max_left _ _).trans hlarge) hm e (fun _ => b) (fun _ => b)
      (fun _ => ⟨hb.le, by linarith, hb.le, by linarith⟩) hconst.ge
      (fun _ => by rw [hconst]; linarith)
      (fun j => (le_add_of_nonneg_right (prefixGap_nonneg m)).trans (hcost.trans (hsel j)))
      (fun j => hcost.trans (hsel j))
    unfold prefixMixed at hupper
    simp only [hconst, sub_self, variance_const_prefix hm0, zero_div, sub_zero] at hupper
    norm_num at hupper
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at hupper
    have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hsq := Real.sq_sqrt (show 0 ≤ 9 * (Real.log 3 + 1) by positivity)
    dsimp [b] at hupper
    nlinarith [Real.sqrt_nonneg (9 * (Real.log 3 + 1))]
  · apply (le_div_iff₀ hroot).2
    calc
      g t i * Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) :=
        mul_le_mul_of_nonneg_right (hG.2.1 i).2 hroot.le
      _ ≤ 2 * Real.sqrt (max M N : ℕ) := by
        gcongr
        exact_mod_cast (show m ≤ max M N by omega)
      _ ≤ C := le_max_right _ _

private theorem prefixExtend_antitone {n : ℕ} {g : Fin n → ℝ} (hg : Antitone g) :
    AntitoneOn (prefixExtend g) (Set.Iio n) := by
  intro i hi j hj hij
  simpa [prefixExtend, Set.mem_Iio.1 hi, Set.mem_Iio.1 hj] using
    (hg (show (⟨i, hi⟩ : Fin n) ≤ ⟨j, hj⟩ from hij))

private theorem prefix_sum_cap {n : ℕ} {g : Fin n → ℝ}
    (hg : ∀ i, g i ≤ 2) (k : ℕ) :
    ∑ i ∈ range k, prefixExtend g i ≤ 2 * (k : ℝ) := by
  calc
    _ ≤ ∑ _i ∈ range k, (2 : ℝ) := by
      apply sum_le_sum
      intro i _
      by_cases hi : i < n
      · simpa [prefixExtend, hi] using hg ⟨i, hi⟩
      · simp [prefixExtend, hi]
    _ = _ := by simp [mul_comm]

private theorem normalized_prefix_max {g : ℕ → ℝ} {j : ℕ} {c : ℝ} (hc : 0 < c)
    (hj : c * Real.sqrt j < ∑ i ∈ range j, g i) :
    ∃ m ≤ j, 0 < m ∧ ∃ F : ℝ, c < F ∧
      (∀ k ≤ m, ∑ i ∈ range k, g i ≤ F * Real.sqrt k) ∧
      (∑ i ∈ range m, g i = F * Real.sqrt m) := by
  let f (k : ℕ) := (∑ i ∈ range k, g i) / Real.sqrt k
  obtain ⟨m, hm, hmax⟩ := exists_max_image (range (j+1)) f
    ⟨j, mem_range.2 (Nat.lt_succ_self j)⟩
  have hj0 : 0 < j := by
    by_contra! h
    simp [show j = 0 by omega] at hj
  have hfj : c < f j := (lt_div_iff₀ (by positivity)).2 hj
  have hfm : c < f m := hfj.trans_le (hmax j (mem_range.2 (by omega)))
  have hm0 : 0 < m := by
    by_contra! h
    simp [show m = 0 by omega, f, not_lt_of_ge hc.le] at hfm
  have hmj : m ≤ j := by have := mem_range.1 hm; omega
  refine ⟨m, hmj, hm0, f m, hfm, fun k hk => ?_, ?_⟩
  · by_cases hk0 : k = 0
    · simp [hk0]
    · exact (div_le_iff₀ (by positivity : 0 < Real.sqrt (k : ℝ))).1
        (hmax k (mem_range.2 (by omega)))
  · exact (div_mul_cancel₀ _ (by positivity)).symm

set_option maxHeartbeats 800000 in
theorem prefix_uniform {ι : Type*} {f : Filter ι} {size : ι → ℝ}
    {n : ι → ℕ} {g : (t : ι) → Fin (n t) → ℝ} {K G : ℝ}
    (hsize : Tendsto size f atTop) (hK : 0 ≤ K)
    (hG : PrefixFamilyLengths f size n g) (hMix : PrefixFamilyMixed f size n g K)
    (hGp : 0 < G) (hGsq : gammaSq < G^2) :
    ∃ J : ℕ, ∀ᶠ t in f, ∀ j : ℕ, J ≤ j → j ≤ n t → (j : ℝ) ≤ (size t)^2 →
      ∑ i ∈ range j, prefixExtend (g t) i ≤ 2 * G * Real.sqrt j := by
  have hroot : Real.sqrt gammaSq < G := (Real.sqrt_lt' hGp).2 hGsq
  obtain ⟨γ, hγlo, hγhi⟩ := exists_between hroot
  have hγp : 0 < γ := (Real.sqrt_nonneg _).trans_lt hγlo
  have hγsq : gammaSq < γ^2 := (Real.sqrt_lt' hγp).1 hγlo
  obtain ⟨γ', hγ', hγ'G⟩ := exists_between hγhi
  have hγ'p : 0 < γ' := hγp.trans hγ'
  obtain ⟨D, ε, hD, hε, N, hW⟩ := prefix_witness hγp hγsq hγ'
  obtain ⟨M, hM⟩ := hMix (3/8) γ D ε (by norm_num) (by norm_num) hγp hD hε
  obtain ⟨S, hS⟩ := prefix_slack hK (η := γ'-γ) (by linarith)
  obtain ⟨C, hC, hI⟩ := prefix_individual hsize hK hG hMix
  let B := max 1 (max N (max M S))
  have hB : 1 ≤ B := le_max_left _ _
  obtain ⟨r, hr⟩ := exists_nat_gt ((C * (B : ℝ) / (2*γ'))^2)
  have hrpos : 0 < Real.sqrt ((r : ℝ)+1) := by positivity
  have hrroot : C * (B : ℝ) / (2*γ') < Real.sqrt ((r : ℝ)+1) := by
    have h := Real.sq_sqrt (show 0 ≤ (r : ℝ)+1 by positivity)
    nlinarith [sq_nonneg (Real.sqrt ((r : ℝ)+1) - C * (B : ℝ) / (2*γ'))]
  have hrbound : (B : ℝ) * (C / Real.sqrt ((r : ℝ)+1)) ≤ 2 * γ' := by
    have h := (div_lt_iff₀ (show 0 < 2 * γ' by positivity)).1 hrroot
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hrpos).2 (by linarith)
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt (((r : ℝ)/(G-γ'))^2)
  refine ⟨max (r+1) J₀, ?_⟩
  filter_upwards [hM, hsize.eventually hS, hI, hG] with t hM hS hI hG j hj hjn hjT
  by_contra! hbad
  have hrj : r < j := by omega
  have hrn : r < n t := hrj.trans_le hjn
  let u (i : ℕ) := prefixExtend (g t) (r+i)
  have hJ : (r : ℝ) / (G-γ') < Real.sqrt j := by
    have hsq := Real.sq_sqrt (show 0 ≤ (j : ℝ) by positivity)
    have hcast : (J₀ : ℝ) ≤ j := by exact_mod_cast (show J₀ ≤ j by omega)
    rw [← hsq] at hcast
    have hx : 0 ≤ (r : ℝ)/(G-γ') := by positivity
    by_contra! hh
    exact (not_lt_of_ge ((pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2).trans' hcast)) hJ₀
  have hcut : 2 * (r : ℝ) ≤ 2 * (G-γ') * Real.sqrt j := by
    have h := (div_lt_iff₀ (sub_pos.2 hγ'G)).1 hJ
    linarith
  have htail : (2*γ') * Real.sqrt (j-r : ℕ) < ∑ i ∈ range (j-r), u i := by
    have hsum := sum_range_add (f := prefixExtend (g t)) r (j-r)
    rw [Nat.add_sub_of_le hrj.le] at hsum
    have hpre := prefix_sum_cap (fun i => (hG.2.1 i).2) r
    have hrt : Real.sqrt (j-r : ℕ) ≤ Real.sqrt j := by
      gcongr
      exact_mod_cast Nat.sub_le j r
    change (∑ i ∈ range j, prefixExtend (g t) i) =
      (∑ i ∈ range r, prefixExtend (g t) i) + ∑ i ∈ range (j-r), u i at hsum
    nlinarith [mul_le_mul_of_nonneg_left hrt (show 0 ≤ 2*γ' by positivity)]
  obtain ⟨m, hm, hm0, F, hF, hp, heq⟩ := normalized_prefix_max (by positivity) htail
  have hmj : m ≤ j := hm.trans (Nat.sub_le ..)
  have hmT : (m : ℝ) ≤ (size t)^2 := (show (m : ℝ) ≤ j by exact_mod_cast hmj).trans hjT
  have hmn : r+m ≤ n t := by omega
  have hanti : AntitoneOn u (Set.Iio m) := by
    intro i hi k hk hik
    exact prefixExtend_antitone hG.1 (by have := Set.mem_Iio.1 hi; exact Set.mem_Iio.2 (by omega))
      (by have := Set.mem_Iio.1 hk; exact Set.mem_Iio.2 (by omega)) (by omega)
  have hBm : B ≤ m := by
    by_contra! hbadm
    have hhit : (r : ℝ) + 1 ≤ (size t)^2 :=
      (show (r : ℝ)+1 ≤ j by exact_mod_cast (show r+1 ≤ j by omega)).trans hjT
    have hsmall (i : ℕ) (hi : i < m) : u i ≤ C / Real.sqrt ((r : ℝ)+1) := by
      have hai := prefixExtend_antitone hG.1 (Set.mem_Iio.2 hrn)
        (Set.mem_Iio.2 (show r+i < n t by omega)) (Nat.le_add_right r i)
      exact hai.trans (by simpa [prefixExtend, hrn] using hI ⟨r, hrn⟩ hhit)
    have hs : ∑ i ∈ range m, u i ≤ (m : ℝ) * (C / Real.sqrt ((r : ℝ)+1)) := by
      simpa using (sum_le_sum fun i hi => hsmall i (mem_range.1 hi))
    rw [heq] at hs
    have hrt : Real.sqrt (m : ℝ) ≤ B := by
      apply Real.sqrt_le_iff.2
      have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB
      have hmB : (m : ℝ) ≤ B := by exact_mod_cast hbadm.le
      exact ⟨by positivity, by nlinarith⟩
    have hmp : 0 < Real.sqrt (m : ℝ) := by positivity
    have hsq := Real.sq_sqrt (show 0 ≤ (m : ℝ) by positivity)
    have hbound := mul_le_mul_of_nonneg_right hrt (show 0 ≤ C / Real.sqrt ((r : ℝ)+1) by positivity)
    have hFB : F ≤ Real.sqrt (m : ℝ) * (C / Real.sqrt ((r : ℝ)+1)) := by
      apply (le_of_mul_le_mul_right ?_ hmp)
      calc
        F * Real.sqrt (m : ℝ) ≤ (m : ℝ) * (C / Real.sqrt ((r : ℝ)+1)) := hs
        _ = _ := by nth_rw 1 [← hsq]; ring
    exact (not_lt_of_ge (hFB.trans (hbound.trans hrbound))) hF
  obtain ⟨l, s, hw, hf, hstrict⟩ :=
    hW ((le_max_left N _).trans ((le_max_right 1 _).trans hBm)) hF.le hanti hp heq
  have hslack := hS m ((le_max_right M S).trans ((le_max_right N _).trans
    ((le_max_right 1 _).trans hBm))) hmT
  let e : Fin m ↪ Fin (n t) :=
    ⟨fun i => ⟨r+i.val, by have := i.isLt; omega⟩, fun i k h => by
      have he := congrArg Fin.val h
      exact Fin.ext (by dsimp at he; omega)⟩
  have hl (i : Fin m) :
      l i / Real.sqrt m + (γ'-γ) / Real.sqrt m ≤ g t (e i) := by
    have hp' : 0 < Real.sqrt (m : ℝ) := by have := hslack.1; positivity
    rw [← add_div, div_le_iff₀ hp']
    have h := (hw i).2.2.2
    have hi : r+i.val < n t := (e i).isLt
    change l i + (γ'-γ) ≤ g t ⟨r+i.val, hi⟩ * Real.sqrt (m : ℝ)
    rw [mul_comm (g t ⟨r+i.val, hi⟩)]
    simpa [u, prefixExtend, hi] using h
  have hds : γ ≤ mean s := by
    rw [← mean_const_prefix hslack.1 γ]
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => (hw i).1) (by positivity)
  have hup := hM ((le_max_left M S).trans ((le_max_right N _).trans
    ((le_max_right 1 _).trans hBm))) hmT e l s
    (fun i => ⟨hγp.le.trans ((hw i).1.trans (hw i).2.1), (hw i).2.2.1,
      hγp.le.trans (hw i).1, (hw i).2.1.trans (hw i).2.2.1⟩) hds
    (fun i => by norm_num; exact hf.trans (hw i).1)
    (fun i => by linarith [hl i, hslack.2, prefixGap_nonneg m])
    (fun i => by
      have h := div_le_div_of_nonneg_right (hw i).2.1 (Real.sqrt_nonneg (m : ℝ))
      linarith [hl i, hslack.2])
  norm_num at hup
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at hup
  linarith
end

end PiClose

#print axioms PiClose.prefix_individual
#print axioms PiClose.prefix_uniform
