import Mathlib.Data.List.Range

namespace PiExchange.Certificate

def pairs : List (ℕ × ℕ) := [(1,0),(2,0),(3,0),(1,2),(1,4),(6,0)]

def hit (l : List Bool) (p : ℕ × ℕ) : Bool :=
  let g := p.1+p.2
  let a := l.length - (2*g+1)
  let d := fun i => (l[i]?.getD false).toNat
  decide (2*g+1 ≤ l.length) && (List.range (g+1)).all fun j =>
    d (a+j+g) + d (a+j+p.1) == d (a+j+p.2) + d (a+j)

noncomputable def survive (n : ℕ) : List (List Bool) :=
  Nat.rec (motive := fun _ => List (List Bool)) [[]] (fun _ prev =>
    (prev.flatMap fun l => [l ++ [false],l ++ [true]]).filter
      fun l => !(pairs.any (hit l))) n

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem empty : survive 15 = [] := by decide +kernel

def Witness (d : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ a r s : ℕ, (r,s) ∈ pairs ∧ a+2*(r+s) < n ∧
    ∀ j, j ≤ r+s → d (a+j+(r+s)) + d (a+j+r) = d (a+j+s) + d (a+j)

private theorem prefixStep (w : ℕ → Bool) (n : ℕ) :
    Witness (fun i => (w i).toNat) n ∨ (List.range n).map w ∈ survive n := by
  induction n with
  | zero => right; simp [survive]
  | succ n ih =>
    rcases ih with ⟨a,r,s,p,h,f⟩ | ih
    · exact .inl ⟨a,r,s,p,by omega,f⟩
    let l := (List.range (n+1)).map w
    by_cases hh : pairs.any (hit l) = true
    · left
      obtain ⟨⟨r,s⟩,hp,he⟩ := List.any_eq_true.mp hh
      have hl : l.length = n+1 := by simp [l]
      simp only [hit, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range, beq_iff_eq, hl] at he
      let a := n+1-(2*(r+s)+1)
      have ha : a+2*(r+s) < n+1 := by unfold a; omega
      refine ⟨a,r,s,hp,ha,?_⟩
      intro j hj
      have get (i : ℕ) (hi : i < n+1) : l[i]?.getD false = w i := by
        simp [l, hi]
      have h := he.2 j (by omega)
      change (l[a+j+(r+s)]?.getD false).toNat + (l[a+j+r]?.getD false).toNat =
        (l[a+j+s]?.getD false).toNat + (l[a+j]?.getD false).toNat at h
      rwa [get _ (by omega),get _ (by omega),get _ (by omega),get _ (by omega)] at h
    · right
      apply List.mem_filter.mpr
      refine ⟨List.mem_flatMap.mpr ⟨_,ih,?_⟩, by simpa using hh⟩
      cases h : w n <;> simp [List.range_succ,h]

theorem annihilator (w : ℕ → Bool) : Witness (fun i => (w i).toNat) 15 := by
  exact (prefixStep w 15).resolve_right (by rw [empty]; simp)

end PiExchange.Certificate
