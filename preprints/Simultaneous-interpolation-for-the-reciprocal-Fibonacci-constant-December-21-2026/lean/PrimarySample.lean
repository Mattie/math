module

public import PrimaryRows
public import PrimaryCoprime

@[expose] public section

noncomputable section
namespace FibonacciPrimary
open Finset Filter Topology FibonacciMass MeasureScout MeasureScout.Density
open FibonacciSpacing.Numeric

def productAt (rs : List Row) (n : ℕ) (q : ℝ) : ℕ :=
  (rs.map fun r => primaryProduct (rowRanks r n q)).prod

def densityAt (rs : List Row) (q : ℝ) : ℝ :=
  (rs.map fun r => rowDensity r q).sum

theorem productAt_pos (rs : List Row) (n : ℕ) (q : ℝ) : 0 < productAt rs n q := by
  induction rs with
  | nil => simp [productAt]
  | cons r rs ih =>
    unfold productAt at *
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (prod_pos fun d _ => primaryPower_pos d) ih

theorem productAt_lower (rs : List Row) (hrs : ∀ r ∈ rs, r.Valid) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      densityAt rs q-ε ≤ lg (productAt rs n q)/(n:ℝ)^2 := by
  induction rs generalizing ε with
  | nil => exact Eventually.of_forall fun _ _ _ _ => by simpa [productAt,densityAt,lg] using hε.le
  | cons r rs ih =>
    have hr := hrs r (by simp)
    have hs : ∀ s ∈ rs, s.Valid := fun s hs => hrs s (List.mem_cons_of_mem _ hs)
    have hhalf : 0 < ε/2 := by positivity
    filter_upwards [row_lower hr hhalf, ih hs hhalf] with n hn hn' q hq0 hq1
    have he : lg (productAt (r::rs) n q) =
        lg (primaryProduct (rowRanks r n q)) + lg (productAt rs n q) := by
      change lg ((↑(primaryProduct (rowRanks r n q) * productAt rs n q) : ℚ)) = _
      push_cast
      exact lg_mul
        (by exact_mod_cast (show 0 < primaryProduct (rowRanks r n q) from
          prod_pos fun d _ => primaryPower_pos d).ne')
        (by exact_mod_cast (productAt_pos rs n q).ne')
    rw [he, add_div]
    change rowDensity r q + densityAt rs q - ε ≤ _
    linarith [hn q hq0 hq1, hn' q hq0 hq1]

theorem rowRanks_disjoint {n : ℕ} {q : ℝ} {a b : Row}
    (ha : a.Valid) (hb : b.Valid) (hab : separated a b)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : Disjoint (rowRanks a n q) (rowRanks b n q) := by
  rw [Finset.disjoint_left]
  intro d hda hdb
  have hal := (rowEndpoints ha hq0 hq1).1
  have hbl := (rowEndpoints hb hq0 hq1).1
  have hdalo := (mem_innerRanks hal hda).1
  have hdbhi := (mem_innerRanks hbl hdb).2.1
  have hord := mul_le_mul_of_nonneg_left (Row.orderedAt ha hb hab hq0 hq1)
    (Nat.cast_nonneg (α:=ℝ) n)
  linarith

theorem rowRanks_pos {n : ℕ} {q : ℝ} {r : Row}
    (hr : r.Valid) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {d : ℕ} (hd : d ∈ rowRanks r n q) :
    0 < d := by
  have hl := (rowEndpoints hr hq0 hq1).1
  have h := (mem_innerRanks hl hd).1
  exact_mod_cast (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hl).trans_lt h

theorem productAt_dvd {rs : List Row} (hrs : ∀ r ∈ rs, r.Valid)
    (hp : rs.Pairwise separated) {n x : ℕ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hx : ∀ r ∈ rs, ∀ d ∈ rowRanks r n q, primaryPower d ∣ x) :
    productAt rs n q ∣ x := by
  induction rs with
  | nil => simp [productAt]
  | cons r rs ih =>
    obtain ⟨hsep,hp⟩ := List.pairwise_cons.mp hp
    have hr := hrs r (by simp)
    have hs : ∀ s ∈ rs, s.Valid := fun s hs => hrs s (List.mem_cons_of_mem _ hs)
    have hleft := primaryProduct_dvd (S:=rowRanks r n q) (x:=x)
      (fun d hd => ⟨rowRanks_pos hr hq0 hq1 hd,hx r (by simp) d hd⟩)
    have hright := ih hs hp (fun s s_mem d hd => hx s (List.mem_cons_of_mem _ s_mem) d hd)
    have hc : (primaryProduct (rowRanks r n q)).Coprime (productAt rs n q) := by
      unfold productAt
      apply Nat.coprime_list_prod_right_iff.mpr
      intro v hv
      obtain ⟨s,hs_mem,rfl⟩ := List.mem_map.mp hv
      have hsd := rowRanks_disjoint (n:=n) hr (hs s hs_mem) (hsep s hs_mem) hq0 hq1
      unfold primaryProduct
      refine Nat.coprime_prod_left_iff.mpr fun a ha =>
        Nat.coprime_prod_right_iff.mpr fun b hb => ?_
      exact primaryPower_coprime (rowRanks_pos hr hq0 hq1 ha)
        (rowRanks_pos (hs s hs_mem) hq0 hq1 hb)
        (fun eq => (Finset.disjoint_left.mp hsd) ha (by simpa only [eq] using hb))
    change primaryProduct (rowRanks r n q) * productAt rs n q ∣ x
    exact hc.mul_dvd_of_dvd_of_dvd hleft hright

theorem exactMass_simpson (rs : List Row) :
    (exactMass rs : ℝ) =
      (densityAt rs 0 + 4*densityAt rs (1/2) + densityAt rs 1)/6 := by
  induction rs with
  | nil => simp [exactMass,densityAt]
  | cons r rs ih =>
    have hr : ((r.base + r.bonus : ℚ) : ℝ) =
        (rowDensity r 0+4*rowDensity r (1/2)+rowDensity r 1)/6 := by
      rw [r.simpson]
      unfold rowDensity
      ring
    change ((r.base+r.bonus+exactMass rs : ℚ) : ℝ) =
      ((rowDensity r 0 + densityAt rs 0) +
       4*(rowDensity r (1/2)+densityAt rs (1/2)) +
       (rowDensity r 1+densityAt rs 1))/6
    rw [Rat.cast_add, hr, ih]
    ring

theorem verified_density_mean :
    (mass:ℝ) ≤ (densityAt rows 0 + 4*densityAt rows (1/2) + densityAt rows 1)/6 := by
  rw [← exactMass_simpson]
  exact_mod_cast verified_rows.2.2.2

theorem verified_sample_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      densityAt rows q-ε ≤ lg (productAt rows n q)/(n:ℝ)^2 :=
  productAt_lower rows verified_rows.1 hε

theorem verified_sample_dvd {n x : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hx : ∀ r ∈ rows, ∀ d ∈ rowRanks r n q, primaryPower d ∣ x) :
    productAt rows n q ∣ x :=
  productAt_dvd verified_rows.1 verified_rows.2.1 hq0 hq1 hx

end FibonacciPrimary
