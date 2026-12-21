module

public import ThinDivisors
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section

open Module Polynomial

namespace Thin

noncomputable section

variable {K : Type*} [Field K]

def reflectLinear (N : ℕ) : K[X] →ₗ[K] K[X] where
  toFun := reflect N
  map_add' p q := reflect_add p q N
  map_smul' c p := by
    simp only [RingHom.id_apply, smul_eq_C_mul]
    exact reflect_C_mul p c N

def contractLinear (u v : K[X]) : (K[X] × K[X]) →ₗ[K] K[X] where
  toFun A := contract A u v
  map_add' A B := by
    change (A.1 + B.1) * u + (A.2 + B.2) * v = A.1 * u + A.2 * v + (B.1 * u + B.2 * v)
    ring
  map_smul' c A := by
    simp only [contract, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_C_mul]
    ring

def forgetLinear (k : ℕ) : Rows K k →ₗ[K] K[X] × K[X] :=
  LinearMap.prodMap (degreeLT K k).subtype (degreeLT K k).subtype

def modLinear (G : K[X]) (hG : G.Monic) : K[X] →ₗ[K] degreeLT K G.natDegree :=
  (modByMonicHom G).codRestrict (degreeLT K G.natDegree) fun p => by
    change p %ₘ G ∈ degreeLT K G.natDegree
    exact mem_degreeLT.mpr (by simpa [degree_eq_natDegree hG.ne_zero] using degree_modByMonic_lt p hG)

theorem modLinear_eq_zero_iff (G : K[X]) (hG : G.Monic) (p : K[X]) :
    modLinear G hG p = 0 ↔ G ∣ p := by
  change (⟨p %ₘ G, _⟩ : degreeLT K G.natDegree) = 0 ↔ G ∣ p
  rw [← modByMonic_eq_zero_iff_dvd hG]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

variable {ι : Type*}

/-- Scalar target values at finite moduli and at infinity. Each remainder
is written in its ordinary polynomial coordinates. -/
abbrev LocalTargets (G : ι → K[X]) (J : ℕ) :=
  (∀ i, degreeLT K (G i).natDegree) × degreeLT K ((X : K[X]) ^ J).natDegree

def localConditions (G : ι → K[X]) (hG : ∀ i, (G i).Monic)
    (u v : ι → K[X]) (J : ℕ) (w : K[X]) (k : ℕ) :
    Rows K k →ₗ[K] LocalTargets G J :=
  (LinearMap.pi fun i => (modLinear (G i) (hG i)).comp
      ((contractLinear (u i) (v i)).comp (forgetLinear k))).prod
    ((modLinear (X ^ J) (monic_X_pow J)).comp <|
      (contractLinear 1 w).comp <|
        ((reflectLinear (k - 1)).prodMap (reflectLinear (k - 1))).comp (forgetLinear k))

theorem localConditions_eq_zero_iff (G : ι → K[X]) (hG : ∀ i, (G i).Monic)
    (u v : ι → K[X]) (J : ℕ) (w : K[X]) (k : ℕ) (A : Rows K k) :
    localConditions G hG u v J w k A = 0 ↔
      (∀ i, G i ∣ contract (forget K A) (u i) (v i)) ∧
      X ^ J ∣ contract (A.1.val.reflect (k - 1), A.2.val.reflect (k - 1)) 1 w := by
  constructor
  · intro h
    refine ⟨fun i => (modLinear_eq_zero_iff (G i) (hG i) _).mp ?_,
      (modLinear_eq_zero_iff (X ^ J) (monic_X_pow J) _).mp ?_⟩
    · exact congrArg (fun p : LocalTargets G J => p.1 i) h
    · exact congrArg Prod.snd h
  · intro ⟨hf, hi⟩
    exact Prod.ext (funext fun i => (modLinear_eq_zero_iff (G i) (hG i) _).mpr (hf i))
      ((modLinear_eq_zero_iff (X ^ J) (monic_X_pow J) _).mpr hi)

theorem finrank_degreeLT (n : ℕ) : finrank K (degreeLT K n) = n := by
  rw [(degreeLTEquiv K n).finrank_eq]
  simp

theorem finrank_localTargets [Fintype ι] (G : ι → K[X]) (J : ℕ) :
    finrank K (LocalTargets G J) = (∑ i, (G i).natDegree) + J := by
  rw [Module.finrank_prod, Module.finrank_pi_fintype]
  simp [finrank_degreeLT]

end

end Thin
