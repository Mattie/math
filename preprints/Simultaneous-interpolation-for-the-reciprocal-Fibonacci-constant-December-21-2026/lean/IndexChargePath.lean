module

public import IndexCrossing

@[expose] public section

namespace FibonacciSpacing

open Matrix
variable {R S : Type*} [CommRing R] [CommRing S]

/-- A previously extracted product and the remaining unit factors may
both be removed before testing the additional congruence. -/
theorem index_short_path_charge (M : Matrix (Fin 2) (Fin 2) R) (Y F : Fin 2 → R)
    (a : R) (h : a • Y = F ᵥ* M)
    (f : R →+* S) (hm : f.mapMatrix M = 0) (ha : IsUnit (f a)) :
    (fun i => f (Y i)) = 0 := by
  obtain ⟨u, hu⟩ := ha
  funext i
  have hv := congrArg (fun z : Fin 2 → R => f (z i)) h
  have hy : ∀ j : Fin 2, f (M j i) = 0 := fun j => congrFun (congrFun hm j) i
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Matrix.vecMul, dotProduct, map_sum,
    hy, mul_zero, Finset.sum_const_zero] at hv
  have hu' := congrArg (fun z : S => (↑(u⁻¹) : S) * z) hv
  rw [← hu, ← mul_assoc, Units.inv_mul, one_mul, mul_zero] at hu'
  exact hu'

/-- In the double crossing, division by an earlier vanishing modulus
preserves the charge when that modulus squared divides the local
determinant. -/
theorem index_double_path_charge [NoZeroDivisors R]
    (L M : Matrix (Fin 2) (Fin 2) R) (Y F : Fin 2 → R)
    (H a : R) (hH : H ≠ 0) (hd : L.det = H^2*a) (hY : H • Y = F ᵥ* L)
    (f : R →+* S) (hr : f H = 0) (hp : f.mapMatrix L * f.mapMatrix M = 0)
    (i j : Fin 2) (hu : IsUnit (f (L i j))) :
    (fun i => f ((Y ᵥ* M) i)) = 0 := by
  have h := divided_row_adjugate L H a hH F Y hY hd
  have hy : (fun i => f (Y i)) ᵥ* (f.mapMatrix L).adjugate = 0 := by
    funext k
    have H' := congrArg (fun v : Fin 2 → R => f (v k)) h
    rw [← RingHom.map_adjugate]
    change ((fun i => f (Y i)) ᵥ* L.adjugate.map f) k = _
    exact (RingHom.map_vecMul f L.adjugate Y k).symm.trans
      (by simpa [Pi.smul_apply,smul_eq_mul,hr] using H')
  have h₀ := after_division_crossing _ _ i j hu hp _ hy
  funext k
  exact (RingHom.map_vecMul f M Y k).trans (congrFun h₀ k)

end FibonacciSpacing
