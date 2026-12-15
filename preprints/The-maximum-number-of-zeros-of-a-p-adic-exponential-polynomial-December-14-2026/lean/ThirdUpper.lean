module

public import ThirdPeak
public import Dilation
public import FieldBound

@[expose] public section

/-! Uniform upper bound including the iterated logarithm. -/

open Polynomial

namespace Expo.Third

open Ball PadicDisk Winner

variable {p e f : ℕ} [Fact p.Prime]

/-- For a maximum the normalized first index is that very maximum. -/
private theorem maximal_record {m n : ℕ} (E : IntermediateField ℚ_[p] ℂ_[p])
    (hn : 2 ≤ n) (h : IsGreatest (counts ℂ_[p] (radius p) n (fun x => x ∈ E)) m) :
    ∃ (l : List (integers ℂ_[p])) (B : ℕ → integers ℂ_[p]),
      l.length ≤ n ∧ (∀ a ∈ l, (a : ℂ_[p]) ∈ E) ∧
      Endpoint.Recurs (Recurrence.functional B) (l.map (fun a => X - C a)).prod ∧
      Wins p (radius p) (fun i => (B i : ℂ_[p])) m := by
  obtain ⟨hr,hr1,hrad⟩ := radius_spec p
  have hp : p.Prime := Fact.out
  obtain ⟨U,d,x,w,hd,hx,hne,hm⟩ := h.1
  obtain ⟨l,B,c,hl,hx',hc,he,hu,hrec⟩ := Upper.normalize U d x w hd hx hne
  have hnB : ∃ j, B j ≠ 0 := by
    obtain ⟨j,_,hj⟩ := hu
    exact ⟨j, fun h => by simp [h] at hj⟩
  obtain ⟨k,_,hw⟩ := exists_winner hp hn hr hr1 hrad B hnB l hl hrec
  have hcnt := (hw.scale hc he).count hp hr hr1 hrad
  have hmk : m = k := Nat.le_antisymm (hcnt.2 hm)
    (h.2 ⟨U,d,x,w,hd,hx,hne,hcnt.1⟩)
  exact ⟨l,B,hl,hx',hrec,hmk.symm ▸ hw⟩

private theorem dilated_list (E : IntermediateField ℚ_[p] ℂ_[p])
    (q : ℕ) (t : ℂ_[p]) (ht : t ∈ E) (ht0 : t ≠ 0)
    (hmax : ∀ y : ℂ_[p], y ∈ E → ‖y‖ < 1 → ‖y‖ ≤ ‖t‖)
    (hres : ∀ y : ℂ_[p], y ∈ E → ‖y‖ ≤ 1 → ‖y^q-y‖ < 1)
    (l : List (integers ℂ_[p])) (hl : ∀ x ∈ l, (x : ℂ_[p]) ∈ E) :
    ∃ z : integers ℂ_[p] → integers ℂ_[p],
      (∀ x ∈ l, t * (z x : ℂ_[p]) = (x : ℂ_[p])^q - x) ∧
      (∀ y ∈ l.map z, (y : ℂ_[p]) ∈ E) := by
  classical
  have hdiv (x : integers ℂ_[p]) (hx : x ∈ l) : ‖((x : ℂ_[p])^q - x)/t‖ ≤ 1 := by
    rw [norm_div,div_le_one (norm_pos_iff.mpr ht0)]
    exact hmax _ (E.sub_mem (E.pow_mem (hl x hx) q) (hl x hx))
      (hres _ (hl x hx) (Ball.le_one x))
  let z (x : integers ℂ_[p]) : integers ℂ_[p] :=
    if hx : x ∈ l then ⟨_,hdiv x hx⟩ else 0
  refine ⟨z,?_,?_⟩
  · intro x hx
    rw [show (z x : ℂ_[p]) = ((x : ℂ_[p])^q - x)/t by simp [z,hx]]
    exact mul_div_cancel₀ _ ht0
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    rw [show (z x : ℂ_[p]) = ((x : ℂ_[p])^q - x)/t by simp [z,hx]]
    exact E.div_mem (E.sub_mem (E.pow_mem (hl x hx) q) (hl x hx)) ht

theorem upper (E : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] E]
    (he : 1 ≤ e) (hf : 1 ≤ f) (t : ℂ_[p]) (ht : t ∈ E) (ht1 : ‖t‖ < 1)
    (hpow : ‖t‖ ^ e = ‖(p : ℂ_[p])‖)
    (hmax : ∀ y : ℂ_[p], y ∈ E → ‖y‖ < 1 → ‖y‖ ≤ ‖t‖)
    (hres : ∀ y : ℂ_[p], y ∈ E → ‖y‖ ≤ 1 → ‖y ^ (p ^ f) - y‖ < 1) :
    ∃ D : ℕ, ∀ n m : ℕ, 2 ≤ n →
      IsGreatest (counts ℂ_[p] (radius p) n (fun x => x ∈ E)) m →
        (p-1)*(m/(p^f)) + e * star p n ≤ (p-1)*(n + e * Nat.clog p n)+D := by
  have hp : p.Prime := Fact.out
  obtain ⟨hr,hr1,hrad⟩ := radius_spec p
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [norm_zero,zero_pow (by omega : e ≠ 0),← hrad] at hpow
    exact (pow_pos hr _).ne hpow
  let u : integers ℂ_[p] := ⟨t,ht1.le⟩
  have hu : u ∣ (p : integers ℂ_[p]) := by
    apply (Ball.dvd_iff (a:=u) ht0).mpr
    rw [show ((p : integers ℂ_[p]) : ℂ_[p]) = p from map_natCast (integers ℂ_[p]).subtype p,
        ← hpow]
    simpa using pow_le_pow_of_le_one (norm_nonneg t) ht1.le he
  obtain ⟨S,hS⟩ := cover p E u ht0 hmax
  obtain ⟨C,hC⟩ := digit_tower hp he ((p+e+1)*(1+S.length*(e+1)*p))
  obtain ⟨D,hD⟩ := upper_transfer hp he C
  refine ⟨D,?_⟩
  intro n m hn hm
  let q := p^f
  let d := m/q
  have hq : 1 < q := one_lt_pow₀ hp.one_lt (show f ≠ 0 by omega)
  have hdn : d ≤ n + e * Nat.clog p n := by
    have h := Envelope.upper E hn he hf t ht1 hpow hmax hres hm.1
    have : d < n + e * Nat.clog p n - 1 :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr (by rw [mul_comm];exact h)
    omega
  by_cases hd : n ≤ d
  · obtain ⟨l,B,hl,hlE,hrec,hw⟩ := maximal_record E hn hm
    have hw' : Wins p (radius p) (fun i => (B i : ℂ_[p])) (q*d + m%q) := by
      rw [show q*d+m%q=m from Nat.div_add_mod _ _]
      exact hw
    obtain ⟨z,hz,hzE⟩ := dilated_list E q t ht ht0 hmax hres l hlE
    obtain ⟨a,har,ha,hpeak⟩ := dilation hp hr hr1 hrad (f:=f) rfl hq
      (Nat.mod_lt m (by omega : 0 < q)) t ht0 l z hz B hrec hw'
    obtain ⟨H,W,hH,hW,hgap⟩ := peak hp he hr hr1 (integers ℂ_[p]).subtype
      (Ball.le_one (K:=ℂ_[p])) u hu (norm_pos_iff.mpr ht0) (hpow.trans hrad.symm)
      S (l.map z) (fun x hx => hS x (hzE x hx)) (by simpa) hd a ha har hpeak
    have hstar : e * star p H ≤ e * ds p (H-1) + W + C := by
      simpa only [Nat.sub_add_cancel (show 1 ≤ H by omega),ds] using hC (H-1) W hgap
    exact hD n d H hn hdn (fun _ => ⟨hH,by omega⟩)
  · exact hD n d 0 hn hdn (fun h => (hd h).elim)

end Expo.Third
