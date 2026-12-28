module

public import SignRule
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-! Counting the residues whose balanced ternary digits satisfy the parity sign rule. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Paired.Balanced

private def signed (d : Fin 3) : ℤ := (d.val : ℤ) - 1

private def encode (L : ℕ) (q : Fin (3^L)) (i : Fin L) : Fin 3 :=
  ⟨(sdigit (q.val : ℤ) i.val + 1).toNat, by
    have hb : -1 ≤ sdigit (q.val : ℤ) i.val ∧ sdigit (q.val : ℤ) i.val ≤ 1 :=
      low_bounds _
    omega⟩

private theorem signed_encode {L : ℕ} (q : Fin (3^L)) (i : Fin L) :
    signed (encode L q i) = sdigit (q.val : ℤ) i.val := by
  have hb : -1 ≤ sdigit (q.val : ℤ) i.val ∧ sdigit (q.val : ℤ) i.val ≤ 1 :=
    low_bounds _
  unfold signed encode
  dsimp only
  omega

private theorem encode_injective (L : ℕ) : Function.Injective (encode L) := by
  intro x y h
  have hpack : pack L (sdigit (x.val : ℤ)) = pack L (sdigit (y.val : ℤ)) := by
    apply pack_congr
    intro i hi
    simpa only [signed_encode] using congrArg signed (congrFun h ⟨i, hi⟩)
  have hm : (x.val : ℤ) ≡ (y.val : ℤ) [ZMOD (3:ℤ)^L] := by
    exact (pack_sdigit_modEq (x.val : ℤ) L).symm.trans
      (hpack ▸ pack_sdigit_modEq (y.val : ℤ) L)
  have hx : (x.val : ℤ) < (3:ℤ)^L := by exact_mod_cast x.isLt
  have hy : (y.val : ℤ) < (3:ℤ)^L := by exact_mod_cast y.isLt
  change (x.val : ℤ) % (3:ℤ)^L = (y.val : ℤ) % (3:ℤ)^L at hm
  rw [Int.emod_eq_of_lt (by positivity) hx, Int.emod_eq_of_lt (by positivity) hy] at hm
  apply Fin.ext
  exact_mod_cast hm

private noncomputable def digitEquiv (L : ℕ) : Fin (3^L) ≃ (Fin L → Fin 3) :=
  Equiv.ofBijective _ ((Nat.bijective_iff_injective_and_card (encode L)).mpr
    ⟨encode_injective L, by simp⟩)

private def evenIndex {L : ℕ} (i : Fin ((L+1)/2)) : Fin L :=
  ⟨2*i.val, by have := i.isLt; omega⟩

private def oddIndex {L : ℕ} (i : Fin (L/2)) : Fin L :=
  ⟨2*i.val+1, by have := i.isLt; omega⟩

private def parityEquiv (L : ℕ) :
    (Fin L → Fin 3) ≃ (Fin ((L+1)/2) → Fin 3) × (Fin (L/2) → Fin 3) where
  toFun f := (f ∘ evenIndex, f ∘ oddIndex)
  invFun p i :=
    if h : i.val % 2 = 0 then p.1 ⟨i.val/2, by have := i.isLt; omega⟩
    else p.2 ⟨i.val/2, by have := i.isLt; omega⟩
  left_inv f := by
    funext i
    dsimp [Function.comp]
    split <;> (congr 1; apply Fin.ext; dsimp [evenIndex, oddIndex]; omega)
  right_inv p := by
    apply Prod.ext <;> funext i
    · dsimp [Function.comp]
      rw [dite_eq_left (show (evenIndex (L := L) i).val % 2 = 0 by dsimp [evenIndex]; omega)]
      apply congrArg p.1
      apply Fin.ext
      dsimp [evenIndex]
      omega
    · dsimp [Function.comp]
      rw [dite_eq_right (show (oddIndex (L := L) i).val % 2 ≠ 0 by dsimp [oddIndex]; omega)]
      apply congrArg p.2
      apply Fin.ext
      dsimp [oddIndex]
      omega

private def NoOpposite {k : ℕ} (f : Fin k → Fin 3) : Prop :=
  ∀ i j, signed (f i) * signed (f j) ≠ -1

private theorem parity_rule (L : ℕ) (f : Fin L → Fin 3) :
    (∀ i j : Fin L, i.val % 2 = j.val % 2 → signed (f i) * signed (f j) ≠ -1) ↔
      NoOpposite (parityEquiv L f).1 ∧ NoOpposite (parityEquiv L f).2 := by
  constructor
  · intro h
    exact ⟨fun i j => h (evenIndex i) (evenIndex j) (by dsimp [evenIndex]; omega),
      fun i j => h (oddIndex i) (oddIndex j) (by dsimp [oddIndex]; omega)⟩
  · rintro ⟨he, ho⟩ i j hp
    have hi := i.isLt
    have hj := j.isLt
    by_cases h : i.val % 2 = 0
    · have ei : evenIndex ⟨i.val/2, by omega⟩ = i := Fin.ext (by dsimp [evenIndex]; omega)
      have ej : evenIndex ⟨j.val/2, by omega⟩ = j := Fin.ext (by dsimp [evenIndex]; omega)
      simpa only [parityEquiv, Equiv.coe_fn_mk, Function.comp_apply, ei, ej] using
        he ⟨i.val/2, by omega⟩ ⟨j.val/2, by omega⟩
    · have oi : oddIndex ⟨i.val/2, by omega⟩ = i := Fin.ext (by dsimp [oddIndex]; omega)
      have oj : oddIndex ⟨j.val/2, by omega⟩ = j := Fin.ext (by dsimp [oddIndex]; omega)
      simpa only [parityEquiv, Equiv.coe_fn_mk, Function.comp_apply, oi, oj] using
        ho ⟨i.val/2, by omega⟩ ⟨j.val/2, by omega⟩

private theorem noOppPair : ∀ a b : Fin 3,
    signed a * signed b ≠ -1 ↔ (a ≠ 0 ∨ b ≠ 2) ∧ (a ≠ 2 ∨ b ≠ 0) := by decide

private theorem noOpposite_iff {k : ℕ} (f : Fin k → Fin 3) :
    NoOpposite f ↔ (∀ i, f i ≠ 0) ∨ (∀ i, f i ≠ 2) := by
  classical
  constructor
  · intro h
    by_cases hn : ∀ i, f i ≠ 0
    · exact Or.inl hn
    · push Not at hn
      obtain ⟨i, hi⟩ := hn
      exact Or.inr fun j => ((noOppPair ..).mp (h i j)).1.resolve_left (not_not_intro hi)
  · rintro (h | h) i j
    · exact (noOppPair ..).mpr ⟨Or.inl (h i), Or.inr (h j)⟩
    · exact (noOppPair ..).mpr ⟨Or.inr (h j), Or.inl (h i)⟩

private theorem card_avoid (k : ℕ) (a : Fin 3) :
    Nat.card {f : Fin k → Fin 3 // ∀ i, f i ≠ a} = 2^k := by
  let e : {f : Fin k → Fin 3 // ∀ i, f i ≠ a} ≃ (Fin k → {d : Fin 3 // d ≠ a}) :=
    { toFun := fun f i => ⟨f.val i, f.property i⟩
      invFun := fun f => ⟨fun i => (f i).val, fun i => (f i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]
  have h : Nat.card {d : Fin 3 // d ≠ a} = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = a)]
    simp
  rw [h]

private theorem card_noOpposite (k : ℕ) :
    Nat.card {f : Fin k → Fin 3 // NoOpposite f} = 2^(k+1)-1 := by
  classical
  let A := Finset.univ.filter (fun f : Fin k → Fin 3 => ∀ i, f i ≠ 0)
  let B := Finset.univ.filter (fun f : Fin k → Fin 3 => ∀ i, f i ≠ 2)
  have hA : A.card = 2^k := by
    rw [← card_avoid k 0, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hB : B.card = 2^k := by
    rw [← card_avoid k 2, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hAB : A ∩ B = {fun _ => 1} := by
    ext f
    simp only [A, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨ha, hb⟩
      funext i
      have aux : ∀ d : Fin 3, d ≠ 0 → d ≠ 2 → d = 1 := by decide
      exact aux (f i) (ha i) (hb i)
    · rintro rfl
      exact ⟨fun _ => (by decide : (1 : Fin 3) ≠ 0),
        fun _ => (by decide : (1 : Fin 3) ≠ 2)⟩
  have hcount : Nat.card {f : Fin k → Fin 3 // NoOpposite f} = (A ∪ B).card := by
    calc
      _ = Nat.card {f // f ∈ A ∪ B} := Nat.card_congr <| Equiv.subtypeEquivRight fun f => by
        simp [A, B, noOpposite_iff]
      _ = _ := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_of_subtype (A ∪ B) fun _ => Iff.rfl
  have h := Finset.card_union_add_card_inter A B
  rw [hAB, Finset.card_singleton, hA, hB] at h
  rw [hcount, pow_succ]
  omega

/-- The number of residues modulo `3^L` satisfying the parity sign rule. -/
theorem card_signRule (L : ℕ) :
    Nat.card {q : Fin (3^L) // SignRule L (q.val : ℤ)} =
      (2^((L+1)/2+1)-1) * (2^(L/2+1)-1) := by
  let e := (digitEquiv L).trans (parityEquiv L)
  have h (q : Fin (3^L)) :
      SignRule L (q.val : ℤ) ↔ NoOpposite (e q).1 ∧ NoOpposite (e q).2 := by
    rw [show e q = parityEquiv L (encode L q) by rfl, ← parity_rule]
    simp only [signed_encode, SignRule]
    exact ⟨fun h i j => h i.val i.isLt j.val j.isLt, fun h i hi j hj => h ⟨i, hi⟩ ⟨j, hj⟩⟩
  let sub := (e.subtypeEquiv h).trans Equiv.subtypeProdEquivProd
  rw [Nat.card_congr sub, Nat.card_prod, card_noOpposite, card_noOpposite]

/-- Precomposition by multiplication with a unit modulo `3^L` preserves the count. -/
theorem card_signRule_mul (L a : ℕ) (ha : Nat.Coprime (3^L) a) :
    Nat.card {q : Fin (3^L) // SignRule L ((a : ℤ)*(q.val : ℤ))} =
      Nat.card {q : Fin (3^L) // SignRule L (q.val : ℤ)} := by
  let mulRes (q : Fin (3^L)) : Fin (3^L) :=
    ⟨(a*q.val) % (3^L), Nat.mod_lt _ (by positivity)⟩
  have hinj : Function.Injective mulRes := by
    intro x y h
    have hm : a*x.val ≡ a*y.val [MOD 3^L] := congrArg Fin.val h
    have hc := hm.cancel_left_of_coprime ha
    change x.val % (3^L) = y.val % (3^L) at hc
    simpa only [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt, ← Fin.ext_iff] using hc
  let e := Equiv.ofBijective mulRes ((Nat.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
  refine Nat.card_congr <| e.subtypeEquiv fun q => ?_
  have hm : (a : ℤ)*(q.val : ℤ) ≡ ((e q).val : ℤ) [ZMOD (3:ℤ)^L] := by
    change (a : ℤ)*(q.val : ℤ) ≡ (((a*q.val) % (3^L) : ℕ) : ℤ) [ZMOD (3:ℤ)^L]
    exact_mod_cast (Nat.mod_modEq (a*q.val) (3^L)).symm
  unfold SignRule
  exact ⟨fun h i hi j hj => by rw [← sdigit_equiv hm hi, ← sdigit_equiv hm hj]; exact h i hi j hj,
    fun h i hi j hj => by rw [sdigit_equiv hm hi, sdigit_equiv hm hj]; exact h i hi j hj⟩

/-- Multiplying the residue by sixteen leaves the sign-rule count unchanged. -/
theorem card_signRule_sixteen (L : ℕ) :
    Nat.card {q : Fin (3^L) // SignRule L (16*(q.val : ℤ))} =
      (2^((L+1)/2+1)-1) * (2^(L/2+1)-1) := by
  exact (card_signRule_mul L 16 ((by decide : Nat.Coprime 3 16).pow_left L)).trans (card_signRule L)

end Erdos406Runs.Intervals.Paired.Balanced
