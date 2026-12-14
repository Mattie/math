module

public import Sequence

@[expose] public section

namespace Multiplicity
open Real Filter
theorem prepared_atTop (p : ℕ) [hp : Fact p.Prime] {α : ℝ} (ha : 0 < α) :
    ∀ᶠ j : ℕ in atTop,
      let b := p^j
      let e := ⌈2*α*b⌉₊
      Prepared p b e (size (p^e+b)) (log p*α) := by
  let A := log p*α
  let m := fun j : ℕ => p^⌈2*α*(↑(p^j:ℕ):ℝ)⌉₊ + p^j
  have hA : 0 < A := mul_pos (log_prime p) ha
  have hb : Tendsto (fun j : ℕ => p^j) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt
  have hm : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_left _ _) hb
  have hbr := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hb
  have hs := size_log (16*logLoss 1+48) (by have := loss_nonneg 1; positivity)
  filter_upwards [hm.eventually (ready 1 A hA),hm.eventually hs,
    (size_real.comp hm).eventually (eventually_ge_atTop (8*(12+log p+3/A))),
    hbr.eventually (eventually_ge_atTop (4/A)),
    hbr.eventually (eventually_ge_atTop ((log p+2)/(2*A))),
    hm.eventually (size_cube 16 (by norm_num))] with j h hsm hbig hl hu hc
  change (log p+2)/(2*A) ≤ (↑(p^j:ℕ):ℝ) at hu
  rw [div_le_iff₀ (by positivity),mul_comm _ (2*A)] at hu
  exact prepare_seq hA rfl ha (pow_pos hp.out.pos j) rfl hl hu rfl h hbig hsm
    (by exact_mod_cast hc)
end Multiplicity
