module

public import SampleBounds
public import SampleFloorWindow
public import SampleLucasFloors

@[expose] public section

noncomputable section
namespace FibonacciSample
open Filter Finset Topology FibonacciMass FibonacciPrimary MeasureScout.Clearing
open FibonacciSpacing.Numeric

theorem neg_distance_gt {r : Row} (hr : r.Valid) {m d : ℕ} (hs : r.mode.positive = false)
    (h : 0 < (remainder r m d:ℝ)/(r.mode.slope:ℝ)) :
    (1:ℝ)/8 < (remainder r m d:ℝ)/(r.mode.slope:ℝ) := by
  have hp : 0 < remainder r m d := by
    exact_mod_cast (div_pos_iff.mp h).elim And.left (fun h => (not_lt_of_ge (slope_pos r).le h.2).elim)
  have hb : (1:ℤ) ≤ remainder r m d := by omega
  have ht : (1:ℝ) ≤ (remainder r m d:ℝ) := by exact_mod_cast hb
  have hc : 0 < (r.mode.slope:ℝ) := slope_pos r
  apply (lt_div_iff₀ hc).mpr
  cases hm : r.mode <;> simp [hm,Mode.positive] at hs
  · have hl := hr.1
    rw [hm] at hl
    obtain ⟨_,_,hl⟩ := hl
    have hEven : Even r.layer := Nat.even_iff.mpr (by omega : r.layer % 2 = 0)
    have hrem : 2 ∣ remainder r m d := by
      unfold remainder orientation
      rw [ite_eq_right (by simp [hm,Mode.positive]),hm,Mode.slope]
      apply dvd_mul_of_dvd_right
      apply dvd_sub
      · exact ⟨4*(m:ℤ), by ring⟩
      · obtain ⟨j,hj⟩ := hEven.two_dvd
        refine ⟨(j:ℤ)*(d:ℤ),?_⟩
        rw [hj]
        push_cast
        ring
    have hbig : (2:ℤ) ≤ remainder r m d := by omega
    have hreal : (2:ℝ) ≤ (remainder r m d:ℝ) := by exact_mod_cast hbig
    simp [Mode.slope]
    linarith
  · simp [Mode.slope]
    linarith
  · simp [Mode.slope]
    linarith

theorem floor_nat_endpoint {d k m : ℕ} :
    ⌊(k:ℝ)*(m:ℝ)/(d:ℝ)⌋ = ((k*m/d:ℕ):ℤ) := by
  rw [← Nat.cast_mul,Int.floor_div_natCast,Int.floor_natCast,Int.natCast_ediv]

theorem no_extra_at {r : Row} {d m : ℕ} (_hd : 0 < d)
    (hp : clearPath r d ((m:ℝ)+1/8))
    (hneq : (m:ℝ)+1/8 ≠ crossing r d) : ¬ d ∣ 8*m+1 := by
  intro he
  obtain ⟨j,hj⟩ := he
  have hreal : 8*(m:ℝ)+1 = (d:ℝ)*(j:ℝ) := by exact_mod_cast hj
  have hx : (j:ℝ)/8*(d:ℝ) = (m:ℝ)+1/8 := by linarith
  have hh := hp 8 (j:ℤ) (Or.inr (Or.inr rfl))
  simp only [Int.cast_natCast,Nat.cast_ofNat,hx] at hh
  have hh' := hh (min_le_left _ _) (le_max_left _ _)
  apply hneq
  rw [← hx,hh']
  rfl

structure EndpointFloors (r : Row) (m d : ℕ) : Prop where
  other_pos : 0 < otherEnd r m d
  sampleFloor (k : ℕ) (hk : r.mode.guardedGrid k) :
    ((k*m/d:ℕ):ℤ) = sideFloor r k r.mode.positive
  otherFloor (k : ℕ) (hk : r.mode.guardedGrid k) :
    ((k*(otherEnd r m d).toNat/d:ℕ):ℤ) = sideFloor r k (!r.mode.positive)
  otherLucas (hm : r.mode = .twoPos) :
    ((7*(otherEnd r m d).toNat/d:ℕ):ℤ) = sideFloor r 7 false
  sampleLucas (hm : r.mode = .twoPos) :
    ((7*m/d:ℕ):ℤ) = sideFloor r 7 true ∨ ((7*m/d:ℕ):ℤ) = sideFloor r 7 true+1
  sampleExtra : ¬d ∣ 8*m+1
  otherExtra : ¬ d ∣ 8*(otherEnd r m d).toNat+1

theorem eventual_endpoint_floors {r : Row} (hr : r.Valid) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℝ, 0 ≤ q → q ≤ 1 → ∀ d ∈ rowRanks r n q, ∀ m : ℕ,
      sample q = (m:ℝ)/(n:ℝ) → EndpointFloors r m d := by
  obtain ⟨B,hB⟩ := sample_in_window hr
  have hlo : 0 < (r.lo:ℝ) := by exact_mod_cast lo_pos hr
  obtain ⟨N,hN⟩ := exists_nat_gt (56/(r.lo:ℝ))
  filter_upwards [hB, no_other_grid hr (B:=5) (by norm_num),
    eventually_gt_atTop (0:ℕ),eventually_ge_atTop N]
    with n hn hwindow hn0 hnN q hq0 hq1 d hd m hm
  have hdLarge : (56:ℝ) < d := by
    have hN' : (N:ℝ) ≤ n := by exact_mod_cast hnN
    have he := (div_lt_iff₀ hlo).mp (hN.trans_le hN')
    have hrow := (mem_innerRanks (rowEndpoints hr hq0 hq1).1 hd).1
    exact he.trans ((mul_le_mul_of_nonneg_left (loAt_ge hr hq0 hq1)
      (Nat.cast_nonneg (α:=ℝ) n)).trans_lt hrow)
  obtain ⟨ho,_,_,_⟩ := hn q hq0 hq1 d hd m hm
  have hdp := rowRanks_pos hr hq0 hq1 hd
  obtain ⟨hs, hsu⟩ := center_interval hr hq0 hq1 hn0 hm hd
  have he := otherEnd_bounds hs.le
  rw [signed_distance] at hs hsu
  let U := r.widthAt q*(n:ℝ) + 5
  have hU : 0 ≤ U := by
    unfold U
    linarith [mul_nonneg (r.widthAt_bounds hr hq0 hq1).1.le (Nat.cast_nonneg (α:=ℝ) n)]
  have hguard := hwindow q hq0 hq1 d hd
  have hmSign (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) :
      -5 ≤ (r.mode.sign:ℝ)*((m:ℝ)+v-crossing r d) ∧
      (r.mode.sign:ℝ)*((m:ℝ)+v-crossing r d) ≤ U := by
    have hsign : (r.mode.sign:ℝ)=1 ∨ (r.mode.sign:ℝ)=-1 := by
      cases hh : r.mode.positive <;> norm_num [Mode.sign,hh]
    rcases hsign with hh|hh <;> rw [hh] at hs hsu ⊢ <;> unfold U <;> constructor <;> linarith
  have heSign (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) :
      -5 ≤ (r.mode.sign:ℝ)*((otherEnd r m d:ℝ)+v-crossing r d) ∧
      (r.mode.sign:ℝ)*((otherEnd r m d:ℝ)+v-crossing r d) ≤ U := by
    have hsign : (r.mode.sign:ℝ)=1 ∨ (r.mode.sign:ℝ)=-1 := by
      cases hh : r.mode.positive <;> norm_num [Mode.sign,hh]
    rcases hsign with hh|hh <;> rw [hh] at he ⊢ <;> constructor <;> linarith [he.1,he.2]
  have hmP (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) : clearPath r d ((m:ℝ)+v) :=
    protected_window (by norm_num) hU (hmSign v hv hv').1 (hmSign v hv hv').2 hguard
  have heP (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) : clearPath r d ((otherEnd r m d:ℝ)+v) :=
    protected_window (by norm_num) hU (heSign v hv hv').1 (heSign v hv hv').2 hguard
  have hm0 := hmP 0 (by norm_num) (by norm_num)
  have he0 := heP 0 (by norm_num) (by norm_num)
  rw [add_zero] at hm0 he0
  have hc : ((otherEnd r m d).toNat:ℝ) = (otherEnd r m d:ℝ) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg ho.le]
  refine ⟨ho,?_,?_,?_,?_,?_,?_⟩
  · intro k hk
    rw [← floor_nat_endpoint]
    cases ht : r.mode.positive
    · have hh : (r.mode.sign:ℝ) = -1 := by simp [Mode.sign,ht]
      rw [hh] at hs
      exact floor_below hdp hk (by linarith) hm0
    · have hh : (r.mode.sign:ℝ) = 1 := by simp [Mode.sign,ht]
      rw [hh] at hs
      exact floor_above hdp hk (by linarith) hm0
  · intro k hk
    rw [← floor_nat_endpoint,hc]
    cases ht : r.mode.positive
    · have hh : (r.mode.sign:ℝ) = -1 := by simp [Mode.sign,ht]
      rw [hh] at he
      exact floor_above hdp hk (by linarith [he.1]) he0
    · have hh : (r.mode.sign:ℝ) = 1 := by simp [Mode.sign,ht]
      rw [hh] at he
      exact floor_below hdp hk (by linarith [he.1]) he0
  · intro hmode
    rw [← floor_nat_endpoint,hc]
    have hOdd : Odd r.layer := Nat.odd_iff.mpr (by simpa [hmode,Mode.layerOK] using hr.1.2.2)
    have he' := he
    simp only [hmode,Mode.sign,Mode.positive,ite_true,Rat.cast_one,one_mul] at he'
    exact lucas_seven_floor_before hmode hOdd hdp (by linarith [he'.2]) (by linarith [he'.1])
  · intro hmode
    rw [← floor_nat_endpoint]
    have hOdd : Odd r.layer := Nat.odd_iff.mpr (by simpa [hmode,Mode.layerOK] using hr.1.2.2)
    have hs' := hs
    have hsu' := hsu
    simp only [hmode,Mode.sign,Mode.positive,ite_true,Rat.cast_one,one_mul] at hs' hsu'
    apply lucas_seven_floor hmode hOdd hdp (by linarith)
    by_contra! hlate
    let k : ℤ := 4*(r.layer:ℤ)+1
    have hk : (k:ℝ)/8*(d:ℝ) = crossing r d+(d:ℝ)/8 := by
      unfold k crossing
      rw [cast_center,hmode,Mode.slope]
      push_cast
      ring
    have hg := hguard 8 k (Or.inr (Or.inr rfl))
    norm_num only [Nat.cast_ofNat] at hg
    rw [hk] at hg
    simp only [hmode,Mode.sign,Mode.positive,ite_true,Rat.cast_one,one_mul] at hg
    have he := hg (by linarith) (by linarith)
    unfold crossing at hk
    rw [he] at hk
    linarith
  · apply no_extra_at hdp (hmP (1/8) (by norm_num) (by norm_num))
    cases ht : r.mode.positive
    · have hh : (r.mode.sign:ℝ) = -1 := by simp [Mode.sign,ht]
      have hx := neg_distance_gt hr ht ((signed_distance r m d).symm ▸ hs)
      rw [signed_distance,hh] at hx
      exact ne_of_lt (by linarith)
    · have hh : (r.mode.sign:ℝ) = 1 := by simp [Mode.sign,ht]
      rw [hh] at hs
      exact ne_of_gt (by linarith)
  · apply no_extra_at hdp (by rw [hc]; exact heP (1/8) (by norm_num) (by norm_num))
    rw [hc]
    have hsign : (r.mode.sign:ℝ)=1 ∨ (r.mode.sign:ℝ)=-1 := by
      cases hh : r.mode.positive <;> norm_num [Mode.sign,hh]
    rcases hsign with hh|hh <;> rw [hh] at he
    · exact ne_of_lt (by linarith [he.1])
    · exact ne_of_gt (by linarith [he.1])

end FibonacciSample
