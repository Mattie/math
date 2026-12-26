import OAI.NumberTheory.PiExponent.Jets.FormalLogJet
import OAI.NumberTheory.PiExponent.Jets.OrdinaryAuxiliaryJet

namespace PiClose

open scoped BigOperators
noncomputable section

def jetWeight {n : ℕ} (w : Fin n → ℚ) (α : Fin n →₀ ℕ) : ℚ :=
  ∑ i, w i * (α i : ℚ)

abbrev JetRows (K : ℕ) {n : ℕ} (v : Fin n → ℚ) (H : ℚ) :=
  Fin K × {α : Fin n →₀ ℕ // jetWeight v α < H}

def jetCentres {m K : ℕ} (a : Fin m → ℂ) (j : Fin K) (i : Fin m) : ℂ :=
  (j.val : ℂ) * a i

def ordinaryJetCoeff {m K : ℕ} (a : Fin m → ℂ) (j : Fin K)
    (α : Fin m →₀ ℕ) (p : MvPolynomial (Fin m) ℂ) : ℂ :=
  MvPowerSeries.coeff α (OAI.PiExponent.OrdinaryAuxiliaryJet.formalJet (jetCentres a j) p)

def fullJetCoeff {m K : ℕ} (a : Fin m → ℂ) (j : Fin K)
    (α : Fin (m + 1) →₀ ℕ) (p : MvPolynomial (Fin (m + 1)) ℂ) : ℂ :=
  MvPowerSeries.coeff α (OAI.PiExponent.FormalLogJet.formalJet (jetCentres a j) p)

def WeightedJetInterpolation {n K : ℕ} (w v : Fin n → ℚ) (c : ℚ)
    (coeff : Fin K → (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℂ → ℂ) : Prop :=
  ∃ B : ℚ, ∀ H : ℚ, 0 ≤ H → ∀ q : JetRows K v H → ℂ,
    ∃ p : MvPolynomial (Fin n) ℂ,
      (∀ α ∈ p.support, jetWeight w α ≤ c * H + B) ∧
      (∀ r : JetRows K v H, coeff r.1 r.2.1 p = q r)

structure ProductGap (m K : ℕ) (x u : Fin m → ℚ) (c : ℚ) : Prop where
  slope_pos : 0 < c
  weight_pos : ∀ i, 0 < x i
  ratio : ∀ i, 1 < c * u i
  gaps : ∀ i : Fin (m - 1),
    ∀ j k : Fin m, j.val = i.val → k.val = j.val + 1 → c * u j * x j ≤ x k
  volume : ((m + 1 : ℕ) : ℚ) * K < c ^ m * ∏ i, u i

structure ProductFullVolume (m K : ℕ) (x u : Fin m → ℚ) (w κ c : ℚ) : Prop where
  w_pos : 0 < w
  κ_pos : 0 < κ
  first : ∀ i : Fin m, i.val = 0 → c * κ ≤ x i
  volume : ((m + 1 : ℕ) : ℚ) ^ 2 * K * (w / κ) < c ^ (m + 1) * ∏ i, u i

def OrdinaryProductInterpolation : Prop :=
  ∀ {m K : ℕ}, 0 < m → 0 < K →
    ∀ (a : Fin m → ℂ), (∀ i, a i ≠ 0) →
    ∀ (x u : Fin m → ℚ) (c : ℚ), ProductGap m K x u c →
    WeightedJetInterpolation x (fun i => u i * x i) c (ordinaryJetCoeff (K := K) a)

def FullProductInterpolation : Prop :=
  ∀ {m K : ℕ}, 0 < m → 0 < K →
    ∀ (a : Fin m → ℂ), (∀ i, a i ≠ 0) →
    ∀ (x u : Fin m → ℚ) (w κ c : ℚ), ProductGap m K x u c →
    ProductFullVolume m K x u w κ c →
    WeightedJetInterpolation (Fin.cases w x) (Fin.cases κ (fun i => u i * x i))
      c (fullJetCoeff (K := K) a)

end

end PiClose
