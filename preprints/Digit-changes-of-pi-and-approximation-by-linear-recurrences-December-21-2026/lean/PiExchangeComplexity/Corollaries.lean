import PiExchangeComplexity.DigitCounts
import PiExchangeComplexity.Certificate
import PiExchangeComplexity.Optimize

namespace PiExchange
open Real Filter Finset

def TwoTemplates (k : ℕ) (v : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, ∃ x y : ℕ → ℕ, ∀ i : ℕ,
    (∀ l < k^r, v (i*k^r+l) = x l) ∨ (∀ l < k^r, v (i*k^r+l) = y l)

noncomputable def hamming (b N : ℕ) (v : ℕ → ℕ) :=
  ((range N).filter fun i => digit b i ≠ v i).card

private theorem mesh (b q c a r d : ℕ) (hb : 2 ≤ b) (hc : 0 < c)
    (hr : 1 ≤ r) (cl : c ≤ b^(d*r))
    (ql : b^(H a*r) ≤ q) (qu : q ≤ b^(3*(H a*r))) :
    ∃ i : ℕ, i ≤ d ∧ (c:ℝ) ≤ (q:ℝ)^((i:ℝ)*u a) ∧
      (q:ℝ)^((i:ℝ)*u a + u a) ≤ (c:ℝ)*(b:ℝ)^(6*r) := by
  have br : (2:ℝ) ≤ b := by exact_mod_cast hb
  have bl : 0 < log b := Real.log_pos (by linarith)
  have hp : (0:ℝ) < H a := by exact_mod_cast Hpos a
  have hp' := Hpos a
  have qp : 0 < q := lt_of_lt_of_le (by positivity) ql
  have cp : (0:ℝ) < c := by positivity
  have e := log_le_log cp (show (c:ℝ) ≤ (b:ℝ)^(d*r) by exact_mod_cast cl)
  have l := log_le_log (by positivity) (show (b:ℝ)^(H a*r) ≤ q by exact_mod_cast ql)
  have h := log_le_log (by positivity) (show (q:ℝ) ≤ (b:ℝ)^(3*(H a*r)) by exact_mod_cast qu)
  rw [Real.log_pow] at e l h
  push_cast at e l h
  have xl : r * log b ≤ u a * log q := by unfold u; field_simp; linarith
  have xu : u a * log q ≤ 3 * r * log b := by unfold u; field_simp; linarith
  let y := log c / (u a * log q)
  have yp : 0 < u a * log q := lt_of_lt_of_le (by positivity) xl
  have yn : 0 ≤ y := div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ c from hc))) yp.le
  refine ⟨⌈y⌉₊,Nat.ceil_le.mpr ?_,?_,?_⟩
  · exact (div_le_iff₀ yp).mpr
      (by linarith [mul_le_mul_of_nonneg_left xl (Nat.cast_nonneg (α:=ℝ) d)])
  · rw [Real.le_rpow_iff_log_le cp (by positivity),mul_assoc]
    exact (div_le_iff₀ yp).mp (Nat.le_ceil y)
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_rpow (by positivity),Real.log_mul cp.ne' (by positivity),Real.log_pow]
    push_cast
    have eq : y * (u a * log q) = log c := div_mul_cancel₀ _ yp.ne'
    linarith [mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one yn) yp]

private theorem convolution (b n x y L : ℕ) (hb : 2 ≤ b)
    (rel : ∀ j < L, digit b (n+j+(x+y)) + digit b (n+j+x) =
      digit b (n+j+y) + digit b (n+j)) :
    ∃ p : ℤ, (b:ℝ)^L * |(((b^x-1)*(b^y+1)*b^n:ℕ):ℝ)*π-p| ≤ 4 := by
  let t := fun j => tailAt b (n+j+(x+y)) + tailAt b (n+j+x) -
    tailAt b (n+j+y) - tailAt b (n+j)
  have eq : (b:ℝ)^L * t 0 = t L := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [pow_succ',mul_assoc,ih (fun i hi => rel i (by omega))]
      have h := congrArg (Nat.cast : ℕ → ℝ) (rel _ (Nat.lt_succ_self L))
      push_cast at h
      unfold t
      rw [mul_sub,mul_sub,mul_add,tailAt_step b hb,tailAt_step b hb,tailAt_step b hb,
        tailAt_step b hb]
      rw [show n+(L+1)+(x+y) = n+L+(x+y)+1 by omega,
        show n+(L+1)+x = n+L+x+1 by omega,
        show n+(L+1)+y = n+L+y+1 by omega,← Nat.add_assoc n L]
      linarith
  let f := fun i : ℕ => (⌊π*(b:ℝ)^i⌋₊:ℤ)
  let p := f (n+(x+y)) + f (n+x) - f (n+y) - f n
  have he : (((b^x-1)*(b^y+1)*b^n:ℕ):ℝ)*π-p = t 0 := by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (one_le_pow₀ (by omega : 1 ≤ b))]
    unfold p f t tailAt
    push_cast
    simp only [Nat.add_zero,pow_add]
    ring
  refine ⟨p,?_⟩
  rw [he, ← abs_of_nonneg (by positivity : (0:ℝ) ≤ (b:ℝ)^L),← abs_mul,eq,abs_le]
  have ha := tailAt_bounds b (n+L+(x+y))
  have hc := tailAt_bounds b (n+L+x)
  have hd := tailAt_bounds b (n+L+y)
  have hf := tailAt_bounds b (n+L)
  unfold t
  constructor <;> linarith

private theorem templateRelation (v : ℕ → ℕ) (T I : ℕ) (ht : 1 ≤ T)
    (templates : ∃ X Y : ℕ → ℕ, ∀ i : ℕ,
      (∀ l < T, v (i*T+l) = X l) ∨ (∀ l < T, v (i*T+l) = Y l)) :
    ∃ A x y : ℕ, A+2*(x+y) < 15 ∧ 1 ≤ x ∧ x+y ≤ 6 ∧
      ∀ j < (x+y+1)*T,
        v ((I+A)*T+j+(x*T+y*T)) + v ((I+A)*T+j+x*T) =
          v ((I+A)*T+j+y*T) + v ((I+A)*T+j) := by
  classical
  obtain ⟨X,Y,h⟩ := templates
  let w := fun i => decide (∀ l < T, v ((I+i)*T+l) = X l)
  have hw (i l : ℕ) (hl : l < T) :
      v ((I+i)*T+l) = if w i then X l else Y l := by
    by_cases e : ∀ l < T, v ((I+i)*T+l) = X l
    · have ew : w i = true := decide_eq_true e
      simp only [ew,ite_true,e l hl]
    · simpa [w,e] using (h (I+i)).resolve_left e l hl
  obtain ⟨A,x,y,mem,lim,hc⟩ := Certificate.annihilator w
  have he : 1 ≤ x ∧ x+y ≤ 6 := by
    simp [Certificate.pairs] at mem
    omega
  refine ⟨A,x,y,lim,he.1,he.2,?_⟩
  intro j hj
  let k := j/T
  let l := j%T
  have hk : k ≤ x+y := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul ht).mpr hj)
  have hl : l < T := Nat.mod_lt _ ht
  have jl : j = k*T+l := (Nat.div_add_mod' j T).symm
  have e (z : ℕ) : (I+A)*T+j+z*T = (I+(A+k+z))*T+l := by
    calc
      _ = (I+A)*T+(k*T+l)+z*T := by rw [← jl]
      _ = _ := by ring
  have ez : (I+A)*T+j = (I+(A+k))*T+l := by simpa using e 0
  rw [← add_mul,e,e,e,ez,hw _ l hl,hw _ l hl,hw _ l hl,hw _ l hl]
  have eq := hc k hk
  cases h₁ : w (A+k+(x+y)) <;> cases h₂ : w (A+k+x) <;>
    cases h₃ : w (A+k+y) <;> cases h₄ : w (A+k) <;>
    simp_all only [Bool.toNat_false,Bool.toNat_true, Bool.false_eq_true,ite_true,ite_false] <;> omega

private theorem templateMark (a b k j r T I : ℕ) (hb : 2 ≤ b) (_hk : 2 ≤ k)
    (_ha : 1024*k ≤ H a) (sc : H a*r = 2^j) (hr : 1 ≤ r)
    (lo : 2^j ≤ I*T) (hi : I*T+15*T ≤ 2*2^j)
    (small : 12*r ≤ T) (big : T ≤ 12*k*r)
    (v : ℕ → ℕ) (templates : ∃ X Y : ℕ → ℕ, ∀ i : ℕ,
      (∀ l < T, v (i*T+l) = X l) ∨ (∀ l < T, v (i*T+l) = Y l))
    (same : ∀ n, I*T ≤ n → n < I*T+15*T → digit b n = v n) :
    ∃ i < 72*k+3, Marked a b ((i:ℝ)*u a) j := by
  obtain ⟨A,x,y,endpt,xp,gl,rel⟩ := templateRelation v T I (by omega) templates
  let n := (I+A)*T
  let L := (x+y+1)*T
  have width : n+L+(x*T+y*T) ≤ I*T+15*T := by
    have w := Nat.mul_le_mul_right T endpt
    unfold n L
    nlinarith only [w]
  have nl : I*T ≤ n := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hl : 12*r ≤ L := small.trans (Nat.le_mul_of_pos_left _ (by omega))
  have rel' (l : ℕ) (h : l < L) :
      digit b (n+l+(x*T+y*T)) + digit b (n+l+x*T) =
      digit b (n+l+y*T) + digit b (n+l) := by
    rw [same _ (by omega) (by omega),same _ (by omega) (by omega),
      same _ (by omega) (by omega),same _ (by omega) (by omega)]
    exact rel l h
  obtain ⟨p,close⟩ := convolution b n (x*T) (y*T) L hb rel'
  let c := (b^(x*T)-1)*(b^(y*T)+1)
  let q := c*b^n
  let z := x*T+y*T
  have cp : 0 < c := by
    have hx : b ≤ b^(x*T) := Nat.le_self_pow (Nat.mul_pos xp (by omega : 0 < T)).ne' _
    exact Nat.mul_pos (by omega) (by omega)
  have cz : c ≤ b^(z+1) := by
    have y1 := one_le_pow₀ (by omega : 1 ≤ b) (n:=y*T)
    have yb := Nat.mul_le_mul_right (b^(y*T)) hb
    exact (Nat.mul_le_mul (Nat.sub_le _ 1)
      (show b^(y*T)+1 ≤ b^(y*T)*b by rw [mul_comm _ b]; omega)).trans
      (by unfold z; rw [pow_succ, pow_add,mul_assoc])
  have csmall : c ≤ b^((72*k+1)*r) := by
    have hz : z ≤ 6*T := by rw [show z = (x+y)*T by unfold z; ring]; gcongr
    refine cz.trans (Nat.pow_le_pow_right (by omega) ?_)
    rw [add_mul,one_mul]
    linarith
  have ql : b^(2^j) ≤ q :=
    (Nat.pow_le_pow_right (by omega) (lo.trans nl)).trans (Nat.le_mul_of_pos_left _ cp)
  have qu : q ≤ b^(3*2^j) := by
    refine (Nat.mul_le_mul_right _ cz).trans ?_
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by omega)
    unfold z
    omega
  obtain ⟨i,hi',cf,up⟩ := mesh b q c a r (72*k+1) hb cp hr csmall
    (by rwa [sc]) (by rwa [sc])
  have q2 : 2 ≤ q := hb.trans ((Nat.le_self_pow (by positivity) _).trans ql)
  refine ⟨i,by omega,.inr ⟨p,q,exceptional_of_close a b q c n p _ q2 cp rfl cf ?_,ql,qu⟩⟩
  have cpow : 4*(c:ℝ)*(b:ℝ)^(6*r) ≤ (b:ℝ)^L := by
    have b2 : 4 ≤ b^2 := le_trans (by decide : 4 ≤ 2^2) (Nat.pow_le_pow_left hb _)
    have e : L = z + T := by unfold L z; ring
    exact_mod_cast (Nat.mul_le_mul_right (b^(6*r)) (Nat.mul_le_mul b2 cz)).trans (by
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega) : _ ≤ b^L)
  have h4 : 4*(q:ℝ)^((i:ℝ)*u a+u a) ≤ (b:ℝ)^L := by linarith
  have he := mul_le_mul_of_nonneg_right h4 (abs_nonneg ((q:ℝ)*π-p))
  change (b:ℝ)^L * |(q:ℝ)*π-p| ≤ 4 at close
  linarith

private theorem templateWindow (k r : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r) :
    ∃ l : ℕ, 12*r ≤ k^l ∧ k^l ≤ 12*k*r := by
  let l := Nat.clog k (12*r)
  refine ⟨l,(Nat.clog_le_iff_le_pow hk).mp le_rfl,?_⟩
  have lp : 0 < l := Nat.clog_pos hk (by omega)
  have prev : k^(l-1) < 12*r := Nat.pow_lt_of_lt_clog (by change l-1 < l; omega)
  rw [show l = l-1+1 by omega, pow_succ]
  exact (Nat.mul_le_mul_right k prev.le).trans (le_of_eq (by ring))

theorem templateFinite (ex : Exclusion) (a b k N : ℕ) (hb : 2 ≤ b) (hk : 2 ≤ k)
    (ha : 1024*k ≤ H a) (hN : 1 ≤ N) (v : ℕ → ℕ) (hv : TwoTemplates k v) :
    H a / (192*k) * (Nat.log 2 N - (72*k+3)*(dim a*ell a)) ≤ hamming b N v := by
  classical
  let J := Nat.log 2 N
  let g := fun i : ℕ => (range J).filter (Marked a b (i*u a))
  let bad := (range (72*k+3)).biUnion g
  let G := range J \ bad
  let S := (range N).filter fun i => digit b i ≠ v i
  have hp : (0:ℝ) < H a := by exact_mod_cast Hpos a
  have count : J - (72*k+3)*(dim a*ell a) ≤ G.card := by
    have h (i) (hi : i ∈ range (72*k+3)) : (g i).card ≤ dim a*ell a := by
      have hle : i ≤ H a := by have := mem_range.mp hi; omega
      have he : (i:ℝ)*u a ≤ 1 := by
        rw [u,← div_eq_mul_one_div,div_le_iff₀ hp,one_mul]; exact_mod_cast hle
      exact markingBound ex a b hb _ (by unfold u; positivity) he _ (fun _ h => (mem_filter.mp h).2)
    have hh : bad.card ≤ (72*k+3)*(dim a*ell a) := (card_biUnion_le ..).trans
      (by simpa using sum_le_sum h)
    have e : (range J).card ≤ ((range J) \ bad).card + bad.card := card_le_card_sdiff_add_card ..
    rw [card_range] at e
    unfold G
    omega
  have good (j : ℕ) (hj : j ∈ G) (i : ℕ) (hi : i < 72*k+3) : ¬ Marked a b (i*u a) j :=
    fun h => (mem_sdiff.mp hj).2 (mem_biUnion.mpr
      ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨(mem_sdiff.mp hj).1,h⟩⟩)
  let r := fun j : ℕ => 2^(j-a)
  have rp (j) : 1 ≤ r j := one_le_pow₀ (by decide)
  have sc (j : ℕ) (hj : j ∈ G) : H a*r j = 2^j := by
    have ej : ell a ≤ j := le_of_not_gt fun h => good j hj 0 (by omega) (.inl h)
    have h : H a ≤ 2^j := (D_large a).2.trans ((by omega : D a ≤ 8*D a).trans
      ((ell_spec a).trans (Nat.pow_le_pow_right (by decide) ej)))
    have le : a ≤ j := by
      by_contra! lt
      exact (Nat.pow_lt_pow_right (by decide : 1 < 2) lt).not_ge h
    unfold r H
    rw [← pow_add,Nat.add_sub_of_le le]
  choose l small big using fun j => templateWindow k (r j) hk (rp j)
  let T := fun j => k^(l j)
  have fit (j : ℕ) (hj : j ∈ G) : H a / (192*k) * (16*T j) ≤ 2^j := by
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 16 (big j))).trans ?_
    rw [← sc j hj,show 16*(12*k*r j) = 192*k*r j by ring,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
  refine (Nat.mul_le_mul_left _ count).trans (cells N _ G S (fun j => 16*T j) fit ?_ ?_)
  · intro j hj i hi
    have lt := mem_range.mp (mem_sdiff.mp hj).1
    have hjN : 2*2^j ≤ N := by
      rw [← pow_succ']
      exact (Nat.le_log_iff_pow_le (by decide) (by omega : N ≠ 0)).mp lt
    have endpt := (Nat.mul_le_mul_right (16*T j) (show i+1 ≤ H a/(192*k) from hi)).trans (fit j hj)
    rw [Nat.succ_mul] at endpt
    let n := 2^j+i*(16*T j)
    let I := n / T j + 1
    have tq : 0 < T j := by unfold T; positivity
    have nI : n ≤ I*T j := (Nat.lt_mul_div_succ n tq).le.trans (by unfold I; rw [mul_comm])
    have In : I*T j ≤ n+T j := by
      unfold I
      rw [Nat.succ_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    have ins : I*T j+15*T j ≤ 2*2^j := by unfold n at In; omega
    by_contra miss
    obtain ⟨d,hd,mark⟩ := templateMark a b k j (r j) (T j) I hb hk ha (sc j hj)
      (rp j) ((Nat.le_add_right ..).trans nI) ins (small j) (big j) v (hv (l j)) (by
        intro t h1 h2
        by_contra ne
        apply miss
        exact ⟨t,mem_filter.mpr ⟨mem_range.mpr (by omega),ne⟩,nI.trans h1,
          by rw [Nat.succ_mul]; unfold n at In; omega⟩)
    exact good j hj d hd mark
  · intro n hn
    exact mem_range.mp (mem_filter.mp hn).1

noncomputable def templateDistance (b k N : ℕ) :=
  sInf {x : ℕ | ∃ v, TwoTemplates k v ∧ (∀ n, v n < b) ∧ hamming b N v = x}

theorem templateSaving (ex : Exclusion) (k : ℕ) (hk : 2 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, 2 ≤ b →
      c*F N ≤ templateDistance b k N := by
  obtain ⟨C,cp,ev⟩ := optimize (72*k+3) (1024*k) (by omega)
  refine ⟨1/(768*k*C),by positivity,?_⟩
  filter_upwards [ev,eventually_ge_atTop 1] with N h hN
  intro b hb
  obtain ⟨a,ha,cap,est⟩ := h
  have high : 1024*k ≤ H a := ha.trans (Nat.lt_two_pow_self (n := a)).le
  have ne : {x : ℕ | ∃ v, TwoTemplates k v ∧ (∀ n, v n < b) ∧ hamming b N v = x}.Nonempty := by
    refine ⟨_,fun _ => 0,?_,fun _ => (show 0 < b by omega),rfl⟩
    exact fun _ => ⟨fun _ => 0,fun _ => 0, fun _ => .inl (fun _ _ => rfl)⟩
  obtain ⟨v,hv,_,he⟩ := Nat.sInf_mem ne
  change hamming b N v = templateDistance b k N at he
  have bound := templateFinite ex a b k N hb hk high hN v hv
  rw [he] at bound
  have ht : H a ≤ 384*k*(H a/(192*k)) := by
    have hh := (Nat.div_mul_le_self (H a) (192*k))
    have hu := Nat.mod_lt (H a) (by positivity : 0 < 192*k)
    have heq := Nat.mod_add_div (H a) (192*k)
    nlinarith
  have jt : Nat.log 2 N ≤ 2*(Nat.log 2 N - (72*k+3)*(dim a*ell a)) := by
    rw [mul_assoc] at cap
    omega
  have le : H a*Nat.log 2 N ≤ 768*k*templateDistance b k N := by
    refine (Nat.mul_le_mul ht jt).trans ?_
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left (768*k) bound)
  have cast : (H a:ℝ)*Nat.log 2 N ≤ 768*k*(templateDistance b k N:ℝ) := by exact_mod_cast le
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  linarith only [est,mul_le_mul_of_nonneg_left cast cp.le]

end PiExchange
