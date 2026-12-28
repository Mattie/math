module

public import SparseLift

@[expose] public section

/-! A quadratic layer bound using the classical Erdős–Turán Sidon construction.
The integer 2p*i+(i² mod p) encodes both coordinates of the modular parabola. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

namespace Sparse

variable {p k i j r s J b d a : ℕ} {S : Finset ℕ}

def place (p i : ℕ) := i^2%p+2*p*i

lemma separate_digits {A B x y t : ℕ} (hx : x < t) (hy : y < t)
    (he : x+t*A=y+t*B) : x=y ∧ A=B := by
  have h := congrArg (· % t) he
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at h
  subst y
  exact ⟨rfl,Nat.mul_left_cancel (by omega) (Nat.add_left_cancel he)⟩

lemma place_inj (hp : 0 < p) (he : place p i=place p j) : i=j := by
  have hb (x : ℕ) : x%p < 2*p := by have := Nat.mod_lt x hp; omega
  exact (separate_digits (hb _) (hb _) he).2

lemma square_root [Fact p.Prime] (hp : 2 < p)
    {x y u v : ZMod p} (hs : x+y=u+v) (ht : x^2+y^2=u^2+v^2) :
    x=u ∨ x=v := by
  have nz : (2:ZMod p) ≠ 0 := by
    have h := ZMod.val_natCast_of_lt hp
    rw [Nat.cast_ofNat] at h
    intro h₀
    simp [h₀] at h
  have h : (2:ZMod p)*((x-u)*(x-v))=0 := by
    linear_combination (x-y-u-v)*hs + ht
  simpa only [mul_eq_zero,nz,false_or,sub_eq_zero] using h

lemma place_sidon [Fact p.Prime] (hp : 2 < p)
    (hi : i < p) (hr : r < p) (hs : s < p)
    (h : place p i+place p j=place p r+place p s) :
    i=r ∨ i=s := by
  have expr (u v : ℕ) : place p u + place p v =
      (u^2%p+v^2%p)+2*p*(u+v) := by unfold place; ring
  rw [expr,expr] at h
  have b (u v : ℕ) : u^2%p+v^2%p < 2*p := by
    have := Nat.mod_lt (u^2) (by omega : 0 < p)
    have := Nat.mod_lt (v^2) (by omega : 0 < p)
    omega
  obtain ⟨h₂,h₁⟩ := separate_digits (b i j) (b r s) h
  have castSum (u v : ℕ) (e : u=v) : (u:ZMod p)=v := congrArg Nat.cast e
  have h₁' := castSum _ _ h₁
  have h₂' := castSum _ _ h₂
  simp only [Nat.cast_add,ZMod.natCast_mod,Nat.cast_pow] at h₁' h₂'
  have back (v : ℕ) (hv : v < p) (e : (i:ZMod p)=v) : i=v := by
    simpa only [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hv] using congrArg ZMod.val e
  exact (square_root hp h₁' h₂').imp (back _ hr) (back _ hs)

def points (J p k : ℕ) := (range k).image (fun i => (J+1)*place p i)

lemma point_count (hp : 0 < p) : (points J p k).card=k := by
  rw [points,Finset.card_image_of_injective,card_range]
  exact fun i j he => place_inj hp (Nat.mul_left_cancel (by omega : 0 < J+1) he)

lemma point_pairs [Fact p.Prime] (hp : 2 < p) (hk : k ≤ p)
    {u v w z : ℕ} (hu : u ∈ points J p k) (hv : v ∈ points J p k)
    (hw : w ∈ points J p k) (hz : z ∈ points J p k)
    (he : u+v=w+z) : u=w ∨ u=z := by
  simp only [points,mem_image,mem_range] at hu hv hw hz
  obtain ⟨i,hi,rfl⟩ := hu
  obtain ⟨j,_,rfl⟩ := hv
  obtain ⟨r,hr,rfl⟩ := hw
  obtain ⟨s,hs,rfl⟩ := hz
  rw [←Nat.mul_add,←Nat.mul_add] at he
  have eq := Nat.mul_left_cancel (by omega : 0 < J+1) he
  rcases place_sidon hp (by omega : i<p) (by omega : r<p) (by omega : s<p) eq with h|h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h])

lemma point_set [Fact p.Prime] (hp : 2 < p) (hk : k ≤ p) (hl : p ≤ 2*k) :
    Separated J ((J+1)*(4*k^2)) (points J p k) := by
  have dvd (u : ℕ) (hu : u ∈ points J p k) : J+1 ∣ u := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact dvd_mul_right _ _
  constructor
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    apply Nat.mul_le_mul_left
    have hi' := mem_range.mp hi
    have h := Nat.mod_lt (i^2) (by omega : 0 < p)
    have h₁ := Nat.mul_le_mul_left (2*p) (show i+1 ≤ k by omega)
    have h₂ := Nat.mul_le_mul_right k hl
    unfold place
    nlinarith only [h,h₁,h₂,hp]
  · exact fun u hu v hv he => gap_mul (dvd u hu) (dvd v hv) he
  · rintro ⟨u,v⟩ huv ⟨w,z⟩ hwz hne
    obtain ⟨hu,hv,h₁⟩ := inPair huv
    obtain ⟨hw,hz,h₂⟩ := inPair hwz
    change u ≤ v at h₁
    change w ≤ z at h₂
    refine gap_mul (dvd_add (dvd u hu) (dvd v hv)) (dvd_add (dvd w hw) (dvd z hz)) ?_
    intro eq
    change u+v=w+z at eq
    have h := point_pairs hp hk hu hv hw hz eq
    have g := point_pairs hp hk hw hz hu hv eq.symm
    exact hne (Prod.ext (by simp; omega) (by simp; omega))

/-- The marks are exactly the ones, including the zero digits beyond the top. -/
lemma marked_bits (T : Finset ℕ) (i : ℕ) : bit (marks T 3) i = 1 ↔ i ∈ T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : T.Nonempty
    · obtain ⟨x,hx,hmax⟩ := T.exists_max_image id h
      have b : Word x (marks (T.erase x) 3) := by
        have sep : Spaced (T.erase x) id 1 := by
          intro u _ v _ he
          simp only [Erdos406Runs.Intervals.Gap,id_eq]
          omega
        have h := wordSum (n:=x) (f:=fun _ => 1) sep (by
          intro y hy
          obtain ⟨ne,hy⟩ := mem_erase.mp hy
          have hs : y ≤ x := hmax y hy
          exact lt_of_le_of_ne hs ne) (fun _ _ => Word.one (by decide))
        simpa only [marks,id_eq,one_mul] using h
      have e : marks T 3 = marks (T.erase x) 3 + 3^x*1 := by
        rw [marks,←sum_erase_add _ _ hx,marks,mul_one]
      rw [e]
      by_cases hi : i < x
      · rw [low_bit _ _ hi,ih _ (erase_ssubset hx),mem_erase]
        exact and_iff_right (ne_of_lt hi)
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
      rw [high_bit b.nonneg b.lt]
      cases r with
      | zero => simp [bit,hx]
      | succ r =>
        have hn : x+(r+1) ∉ T := by
          intro hm
          have : x+(r+1) ≤ x := hmax _ hm
          omega
        have hl : 1 < (3:ℤ)^(r+1) := one_lt_pow₀ (by decide) (by omega)
        simp [bit,Int.ediv_eq_zero_of_lt (by decide : (0:ℤ)≤1) hl,hn]
    · simp [not_nonempty_iff_eq_empty.mp h,marks,bit]

def positions (d : ℕ) (S : Finset ℕ) := insert 0 (S.image (fun i => d+i))

lemma position_count (hd : 0 < d) : (positions d S).card=S.card+1 := by
  have h : 0 ∉ S.image (fun i => d+i) := by
    simp only [mem_image,not_exists,not_and]
    intros
    omega
  rw [positions,card_insert_of_notMem h,card_image_of_injective]
  exact fun i j h => Nat.add_left_cancel h

lemma position_value (hd : 0 < d) : marks (positions d S) 3=1+3^d*marks S 3 := by
  have h : 0 ∉ S.image (fun i => d+i) := by
    simp only [mem_image,not_exists,not_and]
    intros
    omega
  rw [marks,positions,sum_insert h,pow_zero,sum_image (fun _ _ _ _ he => Nat.add_left_cancel he)]
  simp only [marks,pow_add,mul_sum]

def onesAt (a e : ℕ) := (range a).filter (fun i => bit (lowBlock a e) i = 1)

lemma realized_positions {e : ℕ} (h : lowBlock a e=1+3^d*marks S 3)
    (hd : 0 < d) (hb : ∀ i ∈ S, i ≤ b) (ha : d+b < a) :
    onesAt a e = positions d S := by
  rw [←position_value hd] at h
  ext i
  simp only [onesAt,mem_filter,mem_range,h,marked_bits]
  refine and_iff_right_of_imp ?_
  intro hi
  rcases mem_insert.mp hi with rfl|hi
  · omega
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have := hb j hj
  omega

lemma restrict (hs : Separated J b S) {T : Finset ℕ} (ht : T ⊆ S) :
    Separated J b T := by
  have mem (p : Pair) (hp : p ∈ pairs T) : p ∈ pairs S := by
    obtain ⟨ha,hb,hc⟩ := inPair hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ht ha,ht hb⟩,hc⟩
  exact ⟨fun i hi => hs.small i (ht hi),
    fun i hi j hj => hs.single i (ht hi) j (ht hj),
    fun p hp q hq => hs.double p (mem p hp) q (mem q hq)⟩

/-- Any subset may be used, leaving the other digits zero apart from the unit. -/
theorem free_positions (hs : Separated J b S) (hd : 2*b+J+1 ≤ d)
    (ha : 2*d+2*b+J+1 ≤ a) (hc : a ≤ 3*d) :
    ∃ P : Finset ℕ, P.card = S.card ∧ 0 ∉ P ∧
      (∀ i ∈ P, d ≤ i ∧ i ≤ d+b) ∧
      ∀ T ⊆ P, ∀ limit : ℕ, ∃ e > limit, HalfChain a J a e ∧ onesAt a e=insert 0 T := by
  let P := S.image (fun i => d+i)
  have inj : Function.Injective (fun i : ℕ => d+i) := fun _ _ h => Nat.add_left_cancel h
  have pos (i : ℕ) (hi : i ∈ P) : d ≤ i ∧ i ≤ d+b := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    have := hs.small u hu
    omega
  refine ⟨P,card_image_of_injective _ inj,fun h => ?_,pos,?_⟩
  · have := pos 0 h
    omega
  intro T ht limit
  let U := S.filter (fun i => d+i ∈ T)
  have hsub : U ⊆ S := filter_subset _ _
  have huv : U.image (fun i => d+i) = T := by
    ext i
    constructor
    · intro h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hu).2
    · intro h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp (ht h)
      exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,h⟩,rfl⟩
  obtain ⟨e,hl,h,hx⟩ := sparse_lift (restrict hs hsub) hd ha hc limit
  refine ⟨e,hl,h,?_⟩
  rw [realized_positions hx (by omega) (restrict hs hsub).small (by omega),positions,huv]

lemma exists_points (J k : ℕ) :
    ∃ S : Finset ℕ, S.card=k ∧ Separated J ((J+1)*(4*k^2)) S := by
  by_cases hk : 2 ≤ k
  · obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
    let : Fact p.Prime := ⟨hp⟩
    exact ⟨points J p k,point_count hp.pos,point_set (by omega : 2 < p) lo.le hi⟩
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · exact ⟨∅,by simp,by constructor <;> simp [Spaced,pairs]⟩
  · exact ⟨{0},by simp,by constructor <;> simp [Spaced,pairs]⟩

/-- A quadratic cost for k independent digits, at every sufficiently large layer. -/
theorem independent_positions (J k a : ℕ) (ha : (24*k^2+3)*(J+1)+2 ≤ a) :
    ∃ P : Finset ℕ, P.card=k ∧ 0 ∉ P ∧
      (∀ i ∈ P, (a+2)/3 ≤ i ∧ i ≤ (a+2)/3+(J+1)*(4*k^2)) ∧
      ∀ T ⊆ P, ∀ limit : ℕ, ∃ e > limit, HalfChain a J a e ∧ onesAt a e=insert 0 T := by
  obtain ⟨S,hcard,hs⟩ := exists_points J k
  have eq : (24*k^2+3)*(J+1)=3*(2*((J+1)*(4*k^2))+J+1) := by ring
  rw [eq] at ha
  obtain ⟨P,h,h',hr,ht⟩ := free_positions (a:=a) (d:=(a+2)/3) hs
    (by omega) (by omega) (by omega)
  exact ⟨P,h.trans hcard,h',hr,ht⟩

theorem prescribed_weight (J k a : ℕ) (ha : (24*k^2+3)*(J+1)+2 ≤ a) (limit : ℕ) :
    ∃ e > limit, HalfChain a J a e ∧ (onesAt a e).card=k+1 := by
  obtain ⟨P,hc,hz,_,h⟩ := independent_positions J k a ha
  obtain ⟨e,hl,he,hp⟩ := h P (by exact fun _ h => h) limit
  exact ⟨e,hl,he,by rw [hp,card_insert_of_notMem hz,hc]⟩

end Sparse
end Erdos406Runs.Intervals.Long.Gap
