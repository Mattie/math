module

public import GateShift

@[expose] public section

/- Locate the unique singular step of an entire shifted orbit. -/
set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass
namespace FibFrame.Gates
open Packed

variable {K : Type*} [CommRing K]

def along (f : GoldenField[X] →+* K) (j : ℤ) := f.comp (rotate j)

theorem along_add (f : GoldenField[X] →+* K) (i j : ℤ) :
    along (along f i) j = along f (j+i) := by
  apply RingHom.ext
  intro p
  simp only [along,RingHom.comp_apply,rotate_add]

theorem along_zero (f : GoldenField[X] →+* K) : along f 0 = f := by
  apply RingHom.ext
  intro p
  simp only [along,RingHom.comp_apply,rotate_zero]

theorem along_C (f : GoldenField[X] →+* K) (j : ℤ) (z : GoldenField) :
    along f j (C z) = f (C z) := by rw [along,RingHom.comp_apply,rotate_C]

theorem along_X (f : GoldenField[X] →+* K) (j : ℤ) :
    along f j X = f (C (τ^j)) * f X := by rw [along,RingHom.comp_apply,rotate_X,map_mul]

section Domain
variable [IsDomain K]

theorem map_const_ne (f : GoldenField[X] →+* K) {z : GoldenField} (hz : z ≠ 0) :
    f (C z) ≠ 0 := ((f.comp C).injective.ne hz).trans_eq (map_zero (f.comp C))

theorem shifted_base {m : Mode} {r : ℕ} (hr : allowed m r) (f : GoldenField[X] →+* K) :
    f (G m r) = 0 ↔ along f (-shift m r) (base (cell m r)) = 0 := by
  have h := congrArg (along f (-shift m r)) (translate hr)
  rw [map_mul,along_C] at h
  have h' : along f (-shift m r) (rotate (shift m r) (G m r)) = f (G m r) := by
    rw [along,RingHom.comp_apply,rotate_inverse]
  rw [h'] at h
  rw [h,mul_eq_zero]
  exact or_iff_right (map_const_ne f (pow_ne_zero _ (zpow_ne_zero _ τ_ne)))

omit [IsDomain K] in
theorem related_power {b : Cell} (hb : Window b) {f : GoldenField[X] →+* K}
    {j : ℤ} (h : along f j (base b) = 0) :
    (f X)^48 = f (C (τ^((-j)*48-depth b))) := by
  have hi := root_power hb (along f j) h
  rw [along_C] at hi
  have hx : f X = f (C (τ^(-j))) * along f j X := by
    rw [← along_C f j (τ^(-j)),← along_X,along_add,neg_add_cancel,along_zero]
  rw [hx,mul_pow,hi,← map_pow,← map_pow,← map_mul,← C_mul,
    ← zpow_natCast _ 48,← zpow_mul,← zpow_add₀ τ_ne]
  norm_num [sub_eq_add_neg]

theorem singular_unique {b c : Cell} (hb : Window b) (hc : Window c)
    (f : GoldenField[X] →+* K) {i j : ℤ} (h : along f i (base b) = 0)
    (h' : along f j (base c) = 0) : i = j ∧ b = c := by
  have he := (related_power hb h).symm.trans (related_power hc h')
  have hi := τ_inj ((f.comp C).injective he)
  have hb' := depth_bounds hb
  have hc' := depth_bounds hc
  have hij : i = j := by omega
  subst j
  exact ⟨rfl,distinct_base hb hc _ h h'⟩

theorem gate_power {m : Mode} {r : ℕ} (hr : allowed m r) {f : GoldenField[X] →+* K}
    (hf : f (G m r) = 0) :
    (f X)^48 = f (C (τ^(shift m r * 48-depth (cell m r)))) := by
  simpa only [neg_neg] using related_power (window_cell hr) ((shifted_base hr f).mp hf)

theorem gate_nonzero {m : Mode} {r : ℕ} (hr : allowed m r) {f : GoldenField[X] →+* K}
    (hf : f (G m r) = 0) : f X ≠ 0 :=
  fun hz => (map_const_ne f (zpow_ne_zero _ τ_ne))
    ((gate_power hr hf).symm.trans (by rw [hz,zero_pow (by decide : 48 ≠ 0)]))

theorem determinant_at_gate {m : Mode} {r : ℕ} (hr : allowed m r)
    {f : GoldenField[X] →+* K} (hf : f (G m r) = 0) (j : ℤ) :
    along f j T.det = 0 ↔ j = -shift m r := by
  have hx : along f j X ≠ 0 := by
    rw [along_X]
    exact mul_ne_zero (map_const_ne f (zpow_ne_zero _ τ_ne)) (gate_nonzero hr hf)
  rw [det_zero_iff _ hx]
  have h := (shifted_base hr f).mp hf
  constructor
  · rintro ⟨b,hb,hb'⟩
    exact (singular_unique (catalogue_in_window b hb) (window_cell hr) f hb' h).1
  · rintro rfl
    exact ⟨cell m r,mem_catalogue _ (window_cell hr),h⟩
end Domain

end FibFrame.Gates
