module

public import GateProducts
public import GateChoice

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass
namespace FibFrame.Gates
open Packed

def walk (pos : Bool) (h : ℕ) := (U pos h).map inclPoly
def factor (pos : Bool) (j : ℕ) := (hop pos j).map inclPoly
def place (pos : Bool) (j : ℕ) : ℤ := if pos then -((j:ℤ)+1) else j
def slot (m : Mode) (r : ℕ) := if m.positive then turn m r - 1 else turn m r

theorem slot_loc {m : Mode} {r : ℕ} (hr : allowed m r) :
    slot m r < height m r ∧ ∀ i, place m.positive i = -shift m r ↔ i = slot m r := by
  cases hp : m.positive
  · have h := turn_neg hr hp
    simp [slot,place,shift,hp,h.1]
  · obtain ⟨h₁,h₂,_⟩ := turn_pos hr hp
    simp only [slot,place,shift,hp,ite_true]
    exact ⟨by omega, fun i => by omega⟩

theorem incl_comp (z : O) :
    inclPoly.comp (compRingHom (C z*X)) =
      (compRingHom (C (goldenOrderIncl z)*X)).comp inclPoly := by
  apply Polynomial.ringHom_ext
  · intro y
    simp only [RingHom.comp_apply,coe_compRingHom_apply,C_comp,incl_C]
  · simp only [RingHom.comp_apply,coe_compRingHom_apply,X_comp,incl_X,map_mul,incl_C]

theorem incl_t : goldenOrderIncl t = τ := by rw [t,map_neg,map_pow,incl_alpha];rfl

theorem link_eq (M : Block O[X]) (pos : Bool) (j : ℕ) :
    (link M pos j).map inclPoly = if pos then (M.map inclPoly).map (rotate (place pos j))
      else ((M.map inclPoly).map (rotate (place pos j))).adj := by
  cases pos
  · simp only [link,Bool.false_eq_true,ite_false,Block.map_adj,
      Block.map_map,incl_comp,place,zpow_natCast,rotate]
    rw [map_pow goldenOrderIncl,incl_t]
  · simp only [link,ite_true,Block.map_map,incl_comp,
      place,zpow_neg,zpow_add₀ τ_ne,zpow_one,zpow_natCast,rotate]
    rw [map_pow goldenOrderIncl,incl_q,show tau goldenAlpha = τ by rfl,inv_pow,pow_succ]

theorem factor_eq (pos : Bool) (j : ℕ) :
    factor pos j = if pos then T.map (rotate (place pos j))
      else (T.map (rotate (place pos j))).adj := link_eq primitiveMatrix pos j

theorem factor_det (pos : Bool) (j : ℕ) :
    (factor pos j).det = rotate (place pos j) T.det := by
  rw [factor_eq]
  split <;> simp only [Block.det_adj,Block.map_det]

theorem walk_zero (pos : Bool) : walk pos 0 = Block.eye := by rw [walk,U_zero,Block.map_eye]

theorem walk_step (pos : Bool) (h : ℕ) :
    walk pos (h+1) = (walk pos h).mul (factor pos h) := by
  rw [walk,U_step,Block.map_mul]
  rfl

theorem walk_prefix (pos : Bool) {a b : ℕ} (h : a ≤ b) :
    ∃ M, walk pos b = (walk pos a).mul M := by
  induction b, h using Nat.le_induction with
  | base => exact ⟨Block.eye,(Block.mul_eye _).symm⟩
  | succ b _ ih =>
    obtain ⟨M,he⟩ := ih
    exact ⟨M.mul (factor pos b),by rw [walk_step,he,Block.mul_assoc]⟩

theorem cell_divides {m : Mode} {r : ℕ} (hr : allowed m r) : base (cell m r) ∣ T.det := by
  rw [field_factorization]
  have h : base (cell m r) ∣ (catalogue.map base).prod :=
    List.dvd_prod (List.mem_map.mpr ⟨_,mem_catalogue _ (window_cell hr),rfl⟩)
  exact ((h.mul_left _).mul_right _).mul_right _

theorem gate_divides_factor {m : Mode} {r : ℕ} (hr : allowed m r) :
    G m r ∣ (factor m.positive (slot m r)).det := by
  rw [factor_det,((slot_loc hr).2 _).mpr rfl]
  have hu : IsUnit (C ((τ^shift m r)^degree m r)) :=
    (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (zpow_ne_zero _ τ_ne))).map C
  have hd : rotate (shift m r) (G m r) ∣ T.det := by
    rw [translate hr]
    exact (hu.mul_left_dvd).mpr (cell_divides hr)
  have ht := map_dvd (rotate (-shift m r)) hd
  rwa [rotate_inverse] at ht

theorem gate_divides_walk {m : Mode} {r : ℕ} (hr : allowed m r)
    {h : ℕ} (hh : height m r ≤ h) : G m r ∣ (walk m.positive h).det := by
  obtain ⟨M,he⟩ := walk_prefix m.positive (le_trans (slot_loc hr).1 hh)
  rw [he,Block.det_mul,walk_step,Block.det_mul]
  exact ((gate_divides_factor hr).mul_left _).mul_right _

end FibFrame.Gates
