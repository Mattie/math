module

public import SampleOnePath
public import SampleOrderProducts
public import GateRange
public import TestSample

@[expose] public section

set_option maxHeartbeats 1000000
noncomputable section
namespace FibonacciSample
open Filter Topology Finset Matrix Polynomial FibFrame FibonacciMass FibonacciPrimary
open FibFrame.Gates
open FibonacciSpacing.Numeric

theorem rank_sample_dvd {r : Row} {m d p B : ℕ} (hr : r.Valid) (hm : Even m)
    (hg : PathGeometry r m d) (hacc : accepted r d) (hrem : 0 < remainder r m d)
    (hp : p ∈ newPrimes d) (hB : B < p) (h5B : 5 ≤ B)
    (hma : 14*pathStart r m d+1 ≤ B*d) (hmb : 14*pathFinish r m d+1 ≤ B*d)
    {z : ℤ} (hz0 : z ≠ 0) (hzB : z.natAbs ≤ B) {U V : O[X]}
    (hPivot : U*FibFrame.Packed.primitiveMatrix.a+V*FibFrame.Packed.primitiveMatrix.d = C (z:O))
    (A : O[X] × O[X]) (hA : gateCondition A (r.mode,rem r m d)) (u v : ℤ) :
    ((p^rankExponent p d:ℕ):O) ∣
      A.1.eval (pointO m)*(Z m hm.two_dvd u v).1 + A.2.eval (pointO m)*(Z m hm.two_dvd u v).2 := by
  let e := rankExponent p d
  let a := pathStart r m d
  let b := pathFinish r m d
  let h := depth r m d
  let W := (pathBlock a h).mat
  let x := ![(Z a hg.start_even.two_dvd u v).1,(Z a hg.start_even.two_dvd u v).2]
  let y := ![(Z b hg.finish_even.two_dvd u v).1,(Z b hg.finish_even.two_dvd u v).2]
  let F := ![evalAt m A.1, evalAt m A.2]
  let f := reduce p e
  have hp' := new_exponent hg.d_pos hp
  have hp2 : ¬p ∣ 2 := fun H => by have := Nat.le_of_dvd (by decide : 0 < 2) H; omega
  have hp5 : ¬p ∣ 5 := fun H => by have := Nat.le_of_dvd (by decide : 0 < 5) H; omega
  have he : 0 < e := hp'.1.factorization_pos_of_dvd (Nat.fib_pos.mpr hg.d_pos).ne' hp'.2.1
  have hStride := Z_stride_mat a h hg.start_even.two_dvd hg.finish_even.two_dvd u v
  change (pathRight a h*(multiplier b:O)) • W.mulVec x = (pathLeft a h*(multiplier a:O)) • y at hStride
  have hLeft := hasRank_mul (scale_path_left hr hg hp hp5 hB hmb).weak (K_start_exponent hr hg hp hB hma)
  have hRight := hasRank_mul (scale_path_right hr hg hacc hp hp5 hB hmb).weak
    (K_finish_exponent hr hg hp hB hmb)
  have hDet := (path_det_exponent hr hg hacc hp hp5 hB hmb).weak
  change HasRankExponent p e (countP r+countKStart r) (pathLeft a h*(multiplier a:O)) at hLeft
  have hextra : extraSeven r m d ≤ 1 := extraSeven_le r m d
  have hcancel : countC r+extraSeven r m d+countG r+(1-extraSeven r m d) =
      countC r+countG r+1 := by omega
  rw [hcancel] at hRight
  change HasRankExponent p e (countC r+countG r+1) (pathRight a h*(multiplier b:O)) at hRight
  rw [← Block.det_mat] at hDet
  change HasRankExponent p e (countDet r) W.det at hDet
  have hRow := gate_annihilates hr hm hg hacc hrem hp hp2 hp5 he (le_refl _) A hA
  change (f ∘ F) ᵥ* (if r.mode.positive then W.map f else (W.map f).adjugate) = 0 at hRow
  have hFront (hh : r.mode.positive = true) : (f ∘ F) ᵥ* W.map f = 0 := by simpa [hh] using hRow
  have hBack (hh : r.mode.positive = false) : (f ∘ F) ᵥ* (W.map f).adjugate = 0 := by
    simpa [hh] using hRow
  have hBack' (hh : r.mode.positive = false) : (f ∘ F) ᵥ* W.adjugate.map f = 0 := by
    have hMap : W.adjugate.map f = (W.map f).adjugate := by
      simp only [W,← mat_adj_block,← mat_map_block,Block.map_adj]
    rw [hMap]
    exact hBack hh
  have hToY (hh : r.mode.positive = true) (hD : ((p^e:ℕ):O) ∣ F ⬝ᵥ y) :
      ((p^e:ℕ):O) ∣
        A.1.eval (pointO m)*(Z m hm.two_dvd u v).1 + A.2.eval (pointO m)*(Z m hm.two_dvd u v).2 := by
    have hbm : b=m := by simpa [b,hh] using hg.finish_eq
    simpa [F,y,dotProduct,Fin.sum_univ_two,evalAt,hbm] using hD
  have hToX (hh : r.mode.positive = false) (hD : ((p^e:ℕ):O) ∣ F ⬝ᵥ x) :
      ((p^e:ℕ):O) ∣
        A.1.eval (pointO m)*(Z m hm.two_dvd u v).1 + A.2.eval (pointO m)*(Z m hm.two_dvd u v).2 := by
    have ham : a=m := by simp [a,pathStart,hh]
    simpa [F,x,dotProduct,Fin.sum_univ_two,evalAt,ham] using hD
  have hIdeal (hOne : isSlopeOne r) : entryIdeal (W.map f) = ⊤ :=
    one_path_ideal hr hg hacc hOne hp hp5 hB hmb hzB hPivot hz0
  cases hmode : r.mode <;>
    simp [hmode,countP,countC,countG,countKStart,countDet,isSlopeOne,halfModes] at hLeft hRight hDet
  case eightPos | sixPos | twoPos | sixOther =>
    have hs : r.mode.positive = true := by simp [hmode,Mode.positive]
    exact hToY hs (local_forward hp'.1 hLeft hRight W x y F hStride (hFront hs))
  case eightNeg | sixNeg =>
    have hs : r.mode.positive = false := by simp [hmode,Mode.positive]
    exact hToX hs (local_reverse hp'.1 hLeft hRight W hDet x y F hStride (hBack' hs))
  case onePos =>
    have hs : r.mode.positive = true := by simp [hmode,Mode.positive]
    exact hToY hs (local_one_forward hp'.1 hLeft hRight W hDet x y F hStride
      (hIdeal (by simp [isSlopeOne,hmode])) (hFront hs))
  case oneNeg =>
    have hs : r.mode.positive = false := by simp [hmode,Mode.positive]
    exact hToX hs (local_one_reverse hp'.1 hLeft hRight W x y F hStride
      (hIdeal (by simp [isSlopeOne,hmode])) (hBack hs))

theorem eventual_row_sample_credit {r : Row} (hr : r.Valid) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℝ, 0 ≤ q → q ≤ 1 → ∀ d ∈ rowRanks r n q,
      ∀ m : ℕ, ∀ hm : Even m, sample q = (m:ℝ)/(n:ℝ) →
      ∀ A : O[X] × O[X], (∀ b ∈ cells n, gateCondition A b) → ∀ u v : ℤ,
        (primaryPower d:O) ∣
          A.1.eval (pointO m)*(Z m hm.two_dvd u v).1 + A.2.eval (pointO m)*(Z m hm.two_dvd u v).2 := by
  obtain ⟨z,hz0,U,V,hBezout⟩ := FibFrame.Packed.integral_pivot
  obtain ⟨B,hB⟩ := sample_in_window hr
  let T := max B (max 5 z.natAbs)
  filter_upwards [hB,eventual_path_geometry hr,row_prime_large hr T,eventually_gt_atTop (0:ℕ)]
    with n hnB hnGeo hnLarge hn0 q hq0 hq1 d hd m hm hsample A hA u v
  have hg := hnGeo q hq0 hq1 d hd m hm hsample
  have hacc := (mem_innerRanks (rowEndpoints hr hq0 hq1).1 hd).2.2
  obtain ⟨ho,hmB,heB,_⟩ := hnB q hq0 hq1 d hd m hsample
  have hs := center_interval hr hq0 hq1 hn0 hsample hd
  have hrem : 0 < remainder r m d := by
    have hh := (lt_div_iff₀ (slope_pos r)).mp hs.1
    rw [zero_mul] at hh
    exact_mod_cast hh
  have hgo := (gate_index_of_modes hr hm hg.d_pos hacc hrem).1
  have hcast : ((rem r m d:ℕ):ℝ) = (remainder r m d:ℝ) := by
    rw [← Int.cast_natCast]
    exact congrArg (fun x : ℤ => (x:ℝ)) (Int.toNat_of_nonneg hrem.le)
  have hcell : (r.mode,rem r m d) ∈ cells n := by
    apply mem_cells_real.mpr
    refine ⟨hgo,?_⟩
    change (rem r m d:ℝ) ≤ (r.mode.slope:ℝ)*(r.mode.cutoff:ℝ)*(n:ℝ)
    have hw := mul_le_mul_of_nonneg_right (r.widthAt_bounds hr hq0 hq1).2.1 (Nat.cast_nonneg (α:=ℝ) n)
    have hlt := (div_lt_iff₀ (slope_pos r)).mp (hs.2.trans_le hw)
    rw [hcast]
    convert hlt.le using 1; ring
  have hAM : 14*pathStart r m d+1 ≤ T*d := by
    apply le_trans _ (Nat.mul_le_mul_right _ (le_max_left _ _))
    unfold pathStart
    split <;> assumption
  have hBM : 14*pathFinish r m d+1 ≤ T*d := by
    apply le_trans _ (Nat.mul_le_mul_right _ (le_max_left _ _))
    rw [hg.finish_eq]
    split <;> assumption
  apply primaryPower_order_dvd hg.d_pos
  intro p hp
  exact rank_sample_dvd hr hm hg hacc hrem hp (hnLarge q hq0 hq1 d hd p hp)
    ((le_max_left 5 z.natAbs).trans (le_max_right _ _)) hAM hBM hz0
    ((le_max_right 5 z.natAbs).trans (le_max_right _ _)) hBezout A (hA _ hcell) u v

theorem eventually_rowwise_sample_credit (rs : List Row) (hrs : ∀ r ∈ rs, r.Valid) :
    ∀ᶠ n : ℕ in atTop, ∀ r ∈ rs, ∀ q : ℝ, 0 ≤ q → q ≤ 1 → ∀ d ∈ rowRanks r n q,
      ∀ m : ℕ, ∀ hm : Even m, sample q = (m:ℝ)/(n:ℝ) →
      ∀ A : O[X] × O[X], (∀ b ∈ cells n, gateCondition A b) → ∀ u v : ℤ,
        (primaryPower d:O) ∣
          A.1.eval (pointO m)*(Z m hm.two_dvd u v).1 + A.2.eval (pointO m)*(Z m hm.two_dvd u v).2 := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    filter_upwards [eventual_row_sample_credit (hrs r (by simp)),
      ih (fun s hs => hrs s (List.mem_cons_of_mem _ hs))] with n hrn hsn s hs
    rcases List.mem_cons.mp hs with rfl|hs
    · exact hrn
    · exact hsn _ hs

theorem verified_order_sample_dvd :
    ∀ᶠ n : ℕ in atTop, ∀ j < gridCount n, ∀ u v : ℤ, ∀ A : O[X] × O[X],
      (∀ b ∈ cells n, gateCondition A b) →
      (productAt rows n (gridPoint n j):O) ∣
        A.1.eval (pointO (2*(gridStart n+j)))*(orderZ (gridStart n+j) u v).1 +
          A.2.eval (pointO (2*(gridStart n+j)))*(orderZ (gridStart n+j) u v).2 := by
  filter_upwards [eventually_rowwise_sample_credit rows verified_rows.1,eventually_gt_atTop (0:ℕ)]
    with n hn hn0 j hj u v A hA
  obtain ⟨hq0,hq1⟩ := gridPoint_unit hn0 hj
  apply productAt_order_dvd verified_rows.1 verified_rows.2.1 hq0 hq1
  intro r hr d hd
  have hq : sample (gridPoint n j) = ((2*(gridStart n+j):ℕ):ℝ)/(n:ℝ) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using sample_grid hn0 j
  exact hn r hr _ hq0 hq1 d hd _ (even_two.mul_right _) hq A hA u v

end FibonacciSample
