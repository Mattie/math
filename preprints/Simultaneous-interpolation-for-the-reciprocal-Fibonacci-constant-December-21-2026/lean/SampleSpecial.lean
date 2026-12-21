module

public import SamplePathGeometry
public import SampleCounts

@[expose] public section

noncomputable section
namespace FibonacciSample
open Finset FibonacciMass FibonacciPrimary

def isSlopeOne (r : Row) : Prop := r.mode = .onePos ∨ r.mode = .oneNeg
instance (r : Row) : Decidable (isSlopeOne r) := by unfold isSlopeOne; infer_instance

def halfModes (r : Row) : Prop := isSlopeOne r ∨ r.mode = .twoPos

theorem half_modes {r : Row} (hr : r.Valid) (h : r.mode.slope ∣ 2*r.layer) :
    halfModes r := by
  have hl := hr.1
  cases hm : r.mode <;> simp [halfModes,isSlopeOne,hm,Mode.slope,Mode.layerOK] at h hl ⊢ <;>
    omega

theorem centre_one {r : Row} {d : ℕ} (hr : isSlopeOne r) :
    crossing r d = ((r.layer*d:ℕ):ℝ) := by
  obtain hm|hm := hr
  all_goals simp [crossing,cast_center,hm,Mode.slope,Nat.cast_mul]

theorem centre_two {r : Row} {d : ℕ} (hr : r.Valid) (hm : r.mode = .twoPos)
    (hd : 0 < d) (hacc : accepted r d) :
    ∃ c : ℕ, crossing r d = c ∧ Odd c ∧ d ∣ 2*c ∧ ¬d ∣ c := by
  have hD : d % 4 = 2 := by simpa [accepted,hm] using hacc
  have hEven : Even d := Nat.even_iff.mpr (by omega)
  have hl := hr.1
  simp only [hm,Mode.layerOK] at hl
  have hO : Odd r.layer := Nat.odd_iff.mpr hl.2.2
  obtain ⟨c,hc,h2,hn⟩ := two_half_test hO hEven hd
  have hc' : 2*(c:ℝ) = (r.layer:ℝ)*(d:ℝ) := by exact_mod_cast hc
  have hodd : c % 2 = 1 := by
    obtain ⟨u,hu⟩ := hO
    have h : (r.layer*d)%4 = 2 := by rw [Nat.mul_mod,hD]; omega
    omega
  exact ⟨c,by simp [crossing,cast_center,hm,Mode.slope]; linarith,hodd |> Nat.odd_iff.mpr,h2,hn⟩

theorem half_event {r : Row} {m d j i : ℕ} (hr : r.Valid) (hg : PathGeometry r m d)
    (hj : j < depth r m d) (_hi0 : 0 ≤ i) (hi4 : i ≤ 4)
    (h : d ∣ 2*(pathStart r m d+2*j)+i) :
    halfModes r ∧ crossing r d = (pathStart r m d+2*j:ℕ)+(i:ℝ)/2 := by
  let a := pathStart r m d
  let t := a+2*j
  obtain ⟨k,hk⟩ : ∃ k, 2*t+i=d*k := h
  have hk' : 2*(t:ℝ)+(i:ℝ)=(d:ℝ)*(k:ℝ) := by exact_mod_cast hk
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hg.d_pos
  have hval : ((3*(k:ℤ):ℤ):ℝ)/6*(d:ℝ) = (t:ℝ)+(i:ℝ)/2 := by
    push_cast
    linarith
  have hlo : (a:ℝ) ≤ ((3*(k:ℤ):ℤ):ℝ)/6*(d:ℝ) := by
    rw [hval]
    have : (a:ℝ) ≤ t := by exact_mod_cast (show a ≤ t by unfold t; omega)
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hhi : ((3*(k:ℤ):ℤ):ℝ)/6*(d:ℝ) ≤ (pathFinish r m d:ℝ)+2 := by
    rw [hval]
    have ht : t ≤ pathFinish r m d := by unfold t a pathFinish; omega
    have ht' : (t:ℝ) ≤ pathFinish r m d := by exact_mod_cast ht
    have hi' : (i:ℝ) ≤ 4 := by exact_mod_cast hi4
    linarith
  have he := hg.noOther 6 (3*(k:ℤ)) (Or.inl rfl) hlo hhi
  have hcross : crossing r d = (t:ℝ)+(i:ℝ)/2 := by
    rw [← hval]
    unfold crossing
    norm_num only [Nat.cast_ofNat] at he
    rw [he]
  have hcentre : (k:ℝ)/2 = (r.center:ℝ) := by
    push_cast at he
    linarith
  rw [cast_center] at hcentre
  have hkL := (div_eq_div_iff (by norm_num) (slope_pos r).ne').mp hcentre
  have hkNat : k*r.mode.slope = 2*r.layer := by exact_mod_cast (hkL.trans (mul_comm _ _))
  have hdiv : r.mode.slope ∣ 2*r.layer := ⟨k,hkNat.symm.trans (Nat.mul_comm _ _)⟩
  exact ⟨half_modes hr hdiv,hcross⟩

theorem shifted_luc_hit {r : Row} {m d j : ℕ} (hr : r.Valid) (hg : PathGeometry r m d)
    (hacc : accepted r d) (hj : j < depth r m d) (i : ℕ) (hi : i = 1 ∨ i = 2) :
    lucHit d (pathStart r m d+2*j+i) =
      if r.mode = .twoPos ∧ (pathStart r m d+2*j+i:ℝ) = crossing r d then 1 else 0 := by
  let t := pathStart r m d+2*j
  change lucHit d (t+i) = _
  have hti : 2*(t+i)=2*t+2*i := by ring
  unfold lucHit
  split_ifs with hL hR hR
  · rfl
  · exfalso
    obtain ⟨hhalf,hcross⟩ := half_event (r:=r) hr hg hj (i:=2*i)
      (Nat.zero_le _) (by omega) (hti ▸ hL.1)
    have hcross' : crossing r d = ((t+i:ℕ):ℝ) := by
      change crossing r d = (t:ℝ)+((2*i:ℕ):ℝ)/2 at hcross
      push_cast at hcross ⊢
      linarith
    rcases hhalf with ho|ht
    · have he := centre_one (d:=d) ho
      have he' : t+i=r.layer*d := by exact_mod_cast hcross'.symm.trans he
      exact hL.2 (he' ▸ dvd_mul_left _ _)
    · apply hR
      exact ⟨ht,by simpa [t,Nat.cast_add,Nat.cast_mul] using hcross'.symm⟩
  · exfalso
    obtain ⟨c,hc,hodd,hc2,hcn⟩ := centre_two hr hR.1 hg.d_pos hacc
    have hh : t+i=c := by
      have he : (t+i:ℕ) = (pathStart r m d+2*j+i:ℕ) := rfl
      exact_mod_cast (show ((t+i:ℕ):ℝ) = (c:ℝ) by rw [he]; push_cast; exact hR.2.trans hc)
    apply hL
    rw [hh]
    exact ⟨hc2,hcn⟩
  · rfl

theorem shifted_fib_hit {r : Row} {m d j : ℕ} (hr : r.Valid) (hg : PathGeometry r m d)
    (hacc : accepted r d) (hj : j < depth r m d) (i : ℕ) (hi : i=1 ∨ i=3) :
    fibHit d (2*(pathStart r m d+2*j)+i) = 0 := by
  unfold fibHit
  split_ifs with h
  · exfalso
    obtain ⟨hhalf,hcross⟩ := half_event (r:=r) hr hg hj (i:=i) (Nat.zero_le _) (by omega) h
    have hci : ∃ c : ℕ, crossing r d = (c:ℝ) := by
      rcases hhalf with hh|hh
      · exact ⟨r.layer*d,centre_one hh⟩
      · obtain ⟨c,hc,_,_,_⟩ := centre_two hr hh hg.d_pos hacc
        exact ⟨c,hc⟩
    obtain ⟨c,hc⟩ := hci
    rw [hc] at hcross
    have hi' : 2*c=2*(pathStart r m d+2*j)+i := by
      exact_mod_cast (show 2*(c:ℝ)=2*((pathStart r m d+2*j:ℕ):ℝ)+(i:ℝ) by linarith)
    omega
  · rfl

theorem special_cross_exists {r : Row} {m d : ℕ} (hr : r.Valid) (hg : PathGeometry r m d)
    (hm : r.mode = .twoPos) (hacc : accepted r d) :
    ∃ j ∈ range (depth r m d),
      (pathStart r m d+2*j+1:ℝ)=crossing r d := by
  obtain ⟨c,hc,hodd,_,_⟩ := centre_two hr hm hg.d_pos hacc
  let a := pathStart r m d
  let k := (c-a)/2
  have h1 : a < c := by
    have h := hg.start_lt
    rw [hc] at h
    exact_mod_cast h
  have h2 : c < pathFinish r m d := by
    have h := hg.finish_gt
    rw [hc] at h
    exact_mod_cast h
  have ha := hg.start_even.two_dvd
  have hc2 := Nat.odd_iff.mp hodd
  have he : a+2*k+1=c := by unfold a k; omega
  refine ⟨k,mem_range.mpr (by unfold pathFinish at h2; omega),?_⟩
  rw [hc]
  exact_mod_cast he

theorem gHit_local {r : Row} {m d j : ℕ} (hr : r.Valid) (hg : PathGeometry r m d)
    (hacc : accepted r d) (hj : j < depth r m d) :
    gHit d (pathStart r m d+2*j) =
      if r.mode = .twoPos ∧ (pathStart r m d+2*j+1:ℝ)=crossing r d then 1 else 0 := by
  rw [gHit,shifted_fib_hit hr hg hacc hj 1 (Or.inl rfl),
    shifted_fib_hit hr hg hacc hj 3 (Or.inr rfl),
    shifted_luc_hit hr hg hacc hj 1 (Or.inl rfl),shifted_luc_hit hr hg hacc hj 2 (Or.inr rfl)]
  have hn : ¬(r.mode = .twoPos ∧ (pathStart r m d+2*j+2:ℝ)=crossing r d) := by
    rintro ⟨hm,hx⟩
    obtain ⟨c,hc,hodd,_,_⟩ := centre_two hr hm hg.d_pos hacc
    rw [hc] at hx
    have he : pathStart r m d+2*j+2=c := by exact_mod_cast hx
    have h0 := hg.start_even.two_dvd
    have h1 := Nat.odd_iff.mp hodd
    omega
  norm_num only [Nat.cast_ofNat]
  rw [ite_eq_right hn,zero_add,add_zero]

end FibonacciSample
