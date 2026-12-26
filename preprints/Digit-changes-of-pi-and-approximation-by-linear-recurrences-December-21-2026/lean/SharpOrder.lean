import EditedWindow

/-!
# From a sparse lower bound to a half-order bound

A recurrence of nominal order d may use m ≤ d terms. After discarding the
unused d−m terminal digits, use a filter of length m+1+u with alphabet size
2^u. The available number of shifts is then independent of m. Two elementary
inequalities, 2N ≤ 2^S and SN < u², pay for the coefficient sizes and for
the pigeonhole step respectively.
-/

namespace BinaryRank
open Filter Finset

namespace Window
open ShortFilter

variable {x : ℝ} {N E S B R L H m n d q u K : ℕ}

/-- A finite instance of the arithmetic hypothesis. B bounds the binary
height of q, the starting shift, and the exponents of the corrections. -/
def AtScale (x : ℝ) (E S B : ℕ) : Prop :=
  ∀ (q : ℕ) (p : ℤ) (n : ℕ) (a : Fin E → ℤ) (s : Fin E → ℕ),
    1 ≤ q → q ≤ 2^B → n ≤ B →
    (∀ i, |a i| ≤ 1) → (∀ i, s i ≤ B) →
    1 ≤ (2:ℝ)^S * q *
      |(q:ℝ) * 2^n * (x - ∑ i, (a i:ℝ) / 2^(s i)) - (p:ℝ)|

private theorem incompatible {e : ℝ} (he : 0 ≤ e) (hq : q ≤ 2^(H+L))
    (gap : S+(H+L)+H < R) (hi : (2:ℝ)^R * e ≤ (2:ℝ)^H)
    (lo : 1 ≤ (2:ℝ)^S * q * e) : False := by
  have bq : (q:ℝ) ≤ (2:ℝ)^(H+L) := by exact_mod_cast hq
  apply lt_irrefl ((2:ℝ)^R)
  calc
    (2:ℝ)^R ≤ (2:ℝ)^R * (2^S * q * e) := le_mul_of_one_le_right (by positivity) lo
    _ = (2:ℝ)^S * q * (2^R * e) := by ring
    _ ≤ (2:ℝ)^S * 2^(H+L) * 2^H :=
      mul_le_mul (mul_le_mul_of_nonneg_left bq (by positivity)) hi (by positivity) (by positivity)
    _ = (2:ℝ)^(S+(H+L)+H) := by rw [← pow_add,← pow_add]
    _ < (2:ℝ)^R := pow_lt_pow_right₀ (by norm_num) gap

private theorem budget (small : 2*N ≤ 2^S) (wide : S*N < u^2)
    (length : L = m+1+u) (height : H = u+S) (fit : L ≤ N) :
    L*(2^u*2) ≤ 2^H ∧ (L*(2^u*2))^(m+1) < (2^u)^L := by
  have size : L*(2^u*2) ≤ 2^H := by
    rw [height,pow_add,show L*(2^u*2) = 2^u*(2*L) by ring]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 2 fit).trans small)
  refine ⟨size,(Nat.pow_le_pow_left size _).trans_lt ?_⟩
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  have w := (Nat.mul_le_mul_left S (by omega : m+1 ≤ N)).trans_lt wide
  rw [length,height]
  nlinarith only [w]

/-- A finite loss bound valid for each edited window at any admissible scale.
It needs no asymptotic or irrationality hypothesis. -/
theorem finite_order (hx : 0 ≤ x) (lower : AtScale x E S B)
    (room : n+N ≤ B) (small : 2*N ≤ 2^S) (wide : S*N < u^2)
    (v : ℕ → Fin 2) (aff : Affine v N d)
    (edits : ((range N).filter fun k => ⌊x * (2:ℝ)^(n+k+1)⌋₊ % 2 ≠ (v k).val).card ≤ E) :
    N ≤ 2*d+2+4*u+3*S := by
  by_contra! gap
  obtain ⟨m,hm,c,A,rec⟩ := aff
  let T := N-(d-m)
  let L := m+1+u
  let R := N-d-1-u
  let H := u+S
  have rule : Rule v T m := ⟨c,A,fun j hj => rec j (by unfold T at hj; omega)⟩
  obtain ⟨size,capacity⟩ := budget (m:=m) (L:=L) (H:=H) small wide rfl rfl (by unfold L; omega)
  have fit : R+L ≤ T := by unfold R L T; omega
  have loss : S+(H+L)+H < R := by unfold H L R; omega
  obtain ⟨l,hl,f,pos,valueBound,massBound,zero⟩ := annihilator (by decide : 2 ≤ 2)
    rule (by unfold L; omega) (by positivity) capacity size (by omega) fit
  obtain ⟨q,p,lo,hi,error⟩ := approximation (N:=N) (H:=H) (L:=L) hx v n f
    pos valueBound massBound zero (by unfold T at fit; omega)
  obtain ⟨a,s,ha,hs,eq⟩ := sparse v edits
  rw [eq] at error
  have cap : H+L ≤ B := by unfold T at fit; omega
  exact incompatible (abs_nonneg _) hi loss error
    (lower q p n a s lo (hi.trans (Nat.pow_le_pow_right (by decide) cap)) (by omega)
      ha (fun i => (hs i).trans room))

private theorem square_le_two_pow (h : 4 ≤ S) : S^2 ≤ 2^S := by
  induction S, h using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ 2 t]
    nlinarith only [ih,ht,Nat.mul_le_mul_right t ht]

/-- Take S = floor(N / K²). For fixed K the resulting loss is O(N / K). -/
private theorem chooseScale {S₀ : ℕ} (hk : 1 ≤ K)
    (hN : max S₀ (4*K^2+4) * K^2 ≤ N) :
    ∃ S : ℕ, S₀ ≤ S ∧ 1 ≤ S ∧ K^2*S ≤ N ∧ N < 2*K^2*S ∧
      2*N ≤ 2^S ∧ S*N < (2*K*S)^2 := by
  let S := N / K^2
  have pos : 0 < K^2 := by positivity
  have top : max S₀ (4*K^2+4) ≤ S := (Nat.le_div_iff_mul_le pos).mpr hN
  have hs : 4*K^2+4 ≤ S := (le_max_right ..).trans top
  have low : K^2*S ≤ N := Nat.mul_div_le N (K^2)
  have high : N < 2*K^2*S := by
    calc
      N < (S+1)*K^2 := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self S)
      _ ≤ (2*S)*K^2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  refine ⟨S,(le_max_left ..).trans top,by omega,low,high,?_,?_⟩
  · calc
      2*N ≤ 4*K^2*S := by rw [show 4*K^2*S = 2*(2*K^2*S) by ring]; omega
      _ ≤ S^2 := by rw [sq S]; exact Nat.mul_le_mul_right S (by omega)
      _ ≤ _ := square_le_two_pow (by omega)
  · calc
      S*N < S*(2*K^2*S) := Nat.mul_lt_mul_of_pos_left high (by omega)
      _ ≤ S*(4*K^2*S) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
      _ = _ := by ring

private theorem absorb {ε : ℝ} (hε : 0 < ε) (hk : 1 ≤ K) (hK : 10 < ε * (K:ℝ))
    (hs : 1 ≤ S) (low : K^2*S ≤ N) (bound : N ≤ 2*d+2+4*(2*K*S)+3*S) :
    (1/2 - ε) * (N:ℝ) ≤ d := by
  have h1 : (1:ℝ) ≤ S := by exact_mod_cast hs
  have h2 : (S:ℝ) ≤ (K:ℝ)*S := by exact_mod_cast Nat.le_mul_of_pos_left S hk
  have h3 : (N:ℝ) ≤ 2*d+2+4*(2*K*S)+3*S := by exact_mod_cast bound
  have h4 : 10*((K:ℝ)*S) < ε*N := by
    calc
      _ < (ε*K)*((K:ℝ)*S) := mul_lt_mul_of_pos_right hK (by positivity)
      _ = ε*((K:ℝ)^2*S) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast low) hε.le
  linarith only [h1,h2,h3,h4]

end Window

/-- A fixed number of arbitrary changes in any window starting at O(N)
cannot reduce the asymmetric affine order below (1/2−ε)N infinitely often,
provided the original real satisfies the sparse lower bound. -/
theorem halfOrder_of_sparseLower (x : ℝ) (hx : 0 ≤ x)
    (lower : SparseLower x) : HalfOrder x := by
  intro C E ε hε
  obtain ⟨K,hk⟩ := exists_nat_gt (10 / ε)
  have hK : 10 < ε * (K:ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hk
  have hk' : 1 ≤ K := by
    have kp : (0:ℝ) < K := (by positivity : (0:ℝ) < 10 / ε).trans hk
    exact_mod_cast (show 0 < K by exact_mod_cast kp)
  let D := (C+1)*(2*K^2)
  obtain ⟨S₀,beyond⟩ := eventually_atTop.1 (lower D E)
  filter_upwards [eventually_ge_atTop (max S₀ (4*K^2+4) * K^2)] with N hN
  intro n d hn v aff edits
  obtain ⟨S,large,hs,low,high,small,wide⟩ := Window.chooseScale hk' hN
  have room : n+N ≤ D*S := by
    calc
      n+N ≤ (C+1)*N := by rw [add_mul,one_mul]; omega
      _ ≤ (C+1)*(2*K^2*S) := Nat.mul_le_mul_left _ high.le
      _ = _ := (mul_assoc ..).symm
  exact Window.absorb hε hk' hK hs low
    (Window.finite_order hx (E:=E) (S:=S) (beyond S large) room small wide v aff edits)

end BinaryRank

#print axioms BinaryRank.Window.finite_order
#check BinaryRank.halfOrder_of_sparseLower
#print axioms BinaryRank.halfOrder_of_sparseLower
