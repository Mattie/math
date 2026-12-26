-- Adapted for Lean 4.34.1. Imports renamed and module mode removed.

-- Source: PNT+, 127b50e33f6033e2147921167a117af96d9ba4ea, PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support.lean. Apache-2.0.
-- Only the part needed for the prime number theorem is included. See NOTICE.
import Mathlib.Algebra.Notation.Support

namespace Function

variable {α : Type*} [Zero α]

theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp

theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function
