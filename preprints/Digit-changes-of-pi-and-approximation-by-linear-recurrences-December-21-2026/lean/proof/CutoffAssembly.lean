import CutoffTheta
import CutoffTransport
import MeanOrder
import AssemblyDone

open Filter Real
open scoped Topology

namespace PiClose.Run

noncomputable section

variable {a d D : ℝ} (r : Run a d D)

def cutoffOrdOrder (L : ℕ) (u : Fin r.m → ℕ) : MeanExp r.W.xCast → ℕ :=
  meanOrderIndex r.growthDirection r.W.K r.growthV L u

def cutoffOrdCost (α : MeanExp r.W.xCast) : ℝ := (jetWeight r.W.xCast α.exponent : ℝ)

def cutoffEntropyCost (E : ℝ) : ℝ := r.M*r.growthLambdaOrd*(1+E)

structure CutoffLattice where
  L : ℕ
  u : Fin r.m → ℕ
  L_pos : 0 < L
  weights : ∀ i, r.growthV i = (u i : ℚ) / L

theorem exists_cutoffLattice : Nonempty r.CutoffLattice := by
  classical
  let L := ∏ i, (r.growthV i).den
  have hL : 0 < L := Finset.prod_pos fun i _ => (r.growthV i).pos
  have hm (i : Fin r.m) : (r.growthV i).den ∣ L :=
    Finset.dvd_prod_of_mem (fun j => (r.growthV j).den) (Finset.mem_univ i)
  choose v hv using hm
  refine ⟨⟨L, fun i => (r.growthV i).num.toNat * v i, hL, fun i => ?_⟩⟩
  let q := r.growthV i
  have hq : 0 < q := mul_pos (r.W.u_pos i) (r.W.xCast_pos i)
  have hnum : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_pos.2 hq).le]
  have hden : 0 < (q.den : ℚ) := by exact_mod_cast q.pos
  have hvp : 0 < v i := by
    by_contra! h
    have he : v i = 0 := by omega
    have hi := hv i
    rw [he, mul_zero] at hi
    omega
  change q = ((q.num.toNat * v i : ℕ) : ℚ) / (L : ℚ)
  push_cast
  rw [hnum]
  have hmul := congrArg (fun n : ℕ => (n : ℚ)) (hv i)
  push_cast at hmul
  change (L : ℚ) = (q.den : ℚ) * (v i : ℚ) at hmul
  rw [hmul]
  calc
    q = (q.num : ℚ) / q.den := (Rat.num_div_den q).symm
    _ = _ := by field_simp
def CutoffLattice.k {r : Run a d D} (lat : r.CutoffLattice) : ℕ := lat.L*r.W.κ

def CutoffLattice.order {r : Run a d D} (lat : r.CutoffLattice) : MeanExp r.W.xCast → ℕ :=
  r.cutoffOrdOrder lat.L lat.u

def CutoffLattice.cutoff {r : Run a d D} (lat : r.CutoffLattice) (n : ℕ) : ℚ :=
  (n : ℚ)/lat.L

theorem CutoffLattice.k_pos {r : Run a d D} (lat : r.CutoffLattice) (hI : r.GrowthInterpolation) :
    0 < lat.k := Nat.mul_pos lat.L_pos hI.κ_pos

theorem CutoffLattice.k_eq {r : Run a d D} (lat : r.CutoffLattice) :
    (lat.k : ℚ) / lat.L = (r.W.κ : ℚ) := by
  unfold CutoffLattice.k
  push_cast
  rw [mul_comm, mul_div_cancel_right₀ _ (by have := lat.L_pos; positivity)]

theorem cutoffOrdCost_nonneg (α : MeanExp r.W.xCast) : 0 ≤ r.cutoffOrdCost α := by
  have h : (0 : ℚ) ≤ jetWeight r.W.xCast α.exponent :=
    Finset.sum_nonneg fun i _ => mul_nonneg (r.W.xCast_pos i).le (by positivity)
  unfold cutoffOrdCost
  exact_mod_cast h

structure CutoffOrdinaryMoments {r : Run a d D} (lat : r.CutoffLattice) (E : ℝ) : Prop where
  E_nonneg : 0 ≤ E
  entropy : r.GrowthEntropyBound E
  summable : ∀ θ : ℝ, 0 < θ →
    Summable (cutoffBoltzmann lat.order lat.L θ) ∧
    Summable (fun i => r.cutoffOrdCost i * cutoffBoltzmann lat.order lat.L θ i) ∧
    Summable (fun i => ((lat.order i : ℝ)/lat.L) * cutoffBoltzmann lat.order lat.L θ i)
  order_limit : Tendsto
    (fun θ => θ*cutoffThermal lat.order (fun i => (lat.order i : ℝ)/lat.L) lat.L θ)
    (𝓝[>] (0 : ℝ)) (𝓝 r.M)
  cost_upper : ∀ δ > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0,
    θ*cutoffThermal lat.order r.cutoffOrdCost lat.L θ ≤ r.cutoffEntropyCost E + δ

def CutoffTrialBound {r : Run a d D} (lat : r.CutoffLattice) (hI : r.GrowthInterpolation)
    (b : r.GrowthFamily) : Prop :=
  ∀ n : ℕ, cutoffDen lat.order lat.k n * meanDegree (b.initial hI (lat.cutoff n)) ≤
    cutoffCost lat.order (fun i => (lat.L : ℝ)*r.cutoffOrdCost i) lat.k n

theorem CutoffOrdinaryMoments.cofinal {r : Run a d D} {lat : r.CutoffLattice} {E : ℝ}
    (hM : CutoffOrdinaryMoments lat E) (hI : r.GrowthInterpolation) (b : r.GrowthFamily)
    (hTrial : CutoffTrialBound lat hI b) :
    ∀ ε > 0, ∃ᶠ n : ℕ in atTop,
      meanDegree (b.initial hI (lat.cutoff n)) ≤ r.growthInitialDegree E + ε := by
  intro ε hε
  let : Nonempty (MeanExp r.W.xCast) := ⟨MeanExp.ofExponent 0⟩
  have hC : 0 ≤ r.cutoffEntropyCost E := by
    unfold cutoffEntropyCost growthLambdaOrd
    exact mul_nonneg (mul_nonneg r.M_nonneg (exp_nonneg _)) (by linarith [hM.E_nonneg])
  exact cutoff_cofinal_thermal lat.L_pos (lat.k_pos hI) r.M_nonneg hC hε
    r.cutoffOrdCost_nonneg hM.summable hM.order_limit hM.cost_upper hTrial

theorem CutoffOrdinaryMoments.minors {r : Run a d D} {lat : r.CutoffLattice} {E η : ℝ}
    (hM : CutoffOrdinaryMoments lat E) (hI : r.GrowthInterpolation) (b : r.GrowthFamily)
    (hTrial : CutoffTrialBound lat hI b) (hdegree : r.growthDegree E < r.G η)
    (hpower : r.W.cFull r.W.w₀ / (r.M+2) < r.P) (hmax : r.W.cFull r.W.w₀ < 3/2) :
    r.Minors η := by
  obtain ⟨H, hH, hG⟩ := growth_transport_lattice hI b lat.L_pos (hM.cofinal hI b hTrial)
  exact growth_minors_of_mean_sequence hI hdegree hpower hmax H (b.final hI) hH hG

end

end PiClose.Run

namespace PiClose

open Filter
open scoped Topology

/-- The Section 8 reduction with only the two product interpolation theorems,
the ordinary Gibbs moments, and the finite trial-column comparison as inputs. -/
theorem mixedMinors_of_cutoff_inputs
    (ho : OrdinaryProductInterpolation) (hf : FullProductInterpolation)
    (hmean : ∀ {a d D : ℝ} (r : Run a d D) (hI : r.GrowthInterpolation),
      0 < (D+1)/r.t → (D+1)/r.t ≤ 1 → 0 ≤ r.growthAo →
      r.growthAo ≤ (D+1)/r.t → (∀ i, |r.growthBi i| ≤ (D+1)/r.t) →
      ∃ (lat : r.CutoffLattice) (E : ℝ) (b : r.GrowthFamily),
        Run.CutoffOrdinaryMoments lat E ∧ Run.CutoffTrialBound lat hI b) :
    MixedMinors := by
  intro a d D ha ha' hd hD η hη _
  filter_upwards [Run.eventually_growthInterpolation ha ha' hd hD ho hf,
    Run.eventually_growthEntropyData ha ha' hd hD, Run.eventually_growthBounds ha ha' hd hD hη]
    with r hI he hB
  obtain ⟨he0, he1, hAo0, hAo, hBi⟩ := he
  obtain ⟨lat, E, b, hM, hT⟩ := hmean r hI he0 he1 hAo0 hAo hBi
  exact hM.minors hI b hT (hB.2.2.2.2.1 E hM.entropy) hB.2.2.2.2.2.1 hB.2.2.2.2.2.2

end PiClose

#print axioms PiClose.mixedMinors_of_cutoff_inputs
