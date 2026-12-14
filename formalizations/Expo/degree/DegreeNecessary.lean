module

public import DegreeRank
public import DegreeCompression

@[expose] public section

/-! # A weighted obstruction to attaining the absolute maximum in small degree -/

open Polynomial
noncomputable section
namespace Expo.Degree

open Ball PadicDisk

variable {p n : ℕ} [Fact p.Prime]

private lemma obstruction (E : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] E]
    (hd : Module.finrank ℚ_[p] E < n - (if p = 2 then 3 else 2))
    {π : integers ℂ_[p]} (hπ : ‖(π : ℂ_[p])‖ = radius p)
    (hdiv : π ^ (p-1) ∣ (p : integers ℂ_[p]))
    (roots : List (integers ℂ_[p])) (hs : roots.length ≤ n)
    (he : ∀ x ∈ roots, (x : ℂ_[p]) ∈ E) :
    ∃ H : Polynomial (integers ℂ_[p]), H.Monic ∧ H.natDegree = p ^ (n-2) ∧
      product roots ∣ H ∧ Weighted.good p π 1 H := by
  have hp : p.Prime := Fact.out
  obtain ⟨hr,hr1,hrad⟩ := radius_spec p
  let I := cut ℂ_[p] zero_lt_one
  let φ := Ideal.Quotient.mk I
  let T := E.toSubalgebra.toSubring.comap (integers ℂ_[p]).subtype
  have hI : I.IsPrime := Orbit.cut_prime
  have hpc : φ p = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change ‖((p : integers ℂ_[p]) : ℂ_[p])‖ < 1
    rw [Subring.coe_natCast,← hrad]
    exact pow_lt_one₀ hr.le hr1 (Nat.sub_pos_of_lt hp.one_lt).ne'
  have hc : CharP (integers ℂ_[p] ⧸ I) p := by
    rw [map_natCast] at hpc
    exact (congrArg (CharP (integers ℂ_[p] ⧸ I))
      (CharP.ringChar_of_prime_eq_zero hp hpc)).mp inferInstance
  cases roots with
  | nil =>
    refine ⟨X ^ (p ^ (n-2)),monic_X_pow _,by simp,by simp [product],?_⟩
    simpa only [digits_power hp] using FieldBlock.good_X_pow p π (p ^ (n-2))
  | cons c l =>
    obtain ⟨hcE,hl⟩ := List.forall_mem_cons.mp he
    obtain ⟨r,P,v,xs,h⟩ := frame hdiv φ T (c := c) hcE l hl
    have hf : ∀ u : Fin r → ℕ, (∀ i, u i < p) → (∃ i, 0 < u i) →
        ‖∑ i, (u i : ℂ_[p]) * (v i : ℂ_[p])‖ = 1 := by
      intro u hu hu'
      have hn : φ (∑ i, (u i : integers ℂ_[p]) * v i) ≠ 0 := by
        intro hz
        obtain ⟨i,hi⟩ := hu'
        exact hi.ne' (h.indep u hu hz i)
      have hnorm := Orbit.norm_eq_one hn
      change ‖(integers ℂ_[p]).subtype _‖ = 1 at hnorm
      simpa only [map_sum,map_mul,map_natCast,Subring.subtype_apply] using hnorm
    obtain ⟨hrank,hgap⟩ := rank_gap p E (fun i => (v i : ℂ_[p])) h.vectors
      (fun i => le_one (v i)) hf
    let a := n - 2 - r
    let b := if p = 2 then 1 else 0
    have hab : b < a := by unfold a b; split_ifs at * <;> omega
    have hsum : a + r = n - 2 := by unfold a; split_ifs at hd <;> omega
    have hdeg : Module.finrank ℚ_[p] E < r + (a - b) := by
      unfold b
      split_ifs at * <;> omega
    let ys := 0 :: xs.map (fun x => P.eval x)
    have hsize : ys.length ≤ a + 2 := by
      rw [List.length_cons] at hs
      have := h.size
      simp only [ys,List.length_cons,List.length_map]
      unfold a
      omega
    have hsmall : ∀ y ∈ ys, ‖(y : ℂ_[p])‖ ^ (a - b) ≤ ‖(π : ℂ_[p])‖ ^ (p-1) := by
      rw [hπ,hrad]
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [Subring.coe_zero,norm_zero,zero_pow (Nat.sub_pos_of_lt hab).ne']
        exact norm_nonneg _
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      exact hgap (a-b) hdeg _ (h.preserves _ (h.rest x hx))
        (Ideal.Quotient.eq_zero_iff_mem.mp (h.small x hx))
    obtain ⟨F,hm,hdF,hdvd,hF⟩ := compress hp hab (by rwa [hπ]) (by rwa [hπ]) ys hsize hsmall
    refine ⟨F.comp P, hm.comp h.monic (by rw [h.degree];exact pow_ne_zero _ hp.ne_zero),
      ?_,?_,good_comp hp hdiv hF h.coeffs⟩
    · rw [natDegree_comp,hdF,h.degree,← pow_add,hsum]
    · refine h.factor.trans ((pulls_back P xs).trans ?_)
      obtain ⟨G,hG⟩ := hdvd
      rw [hG,mul_comp]
      exact dvd_mul_right _ _

theorem necessary (E : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] E]
    (hn : 2 ≤ n)
    (hnE : p ^ (n - 2) ∈ counts ℂ_[p] (radius p) n (fun x => x ∈ E)) :
    max 1 (n - (if p = 2 then 3 else 2)) ≤ Module.finrank ℚ_[p] E := by
  have hp : p.Prime := Fact.out
  refine max_le (Module.finrank_pos (R := ℚ_[p]) (M := E)) (le_of_not_gt fun hd => ?_)
  obtain ⟨hr,hr1,hrad⟩ := radius_spec p
  obtain ⟨l,B,k,hl,he,hrec,_,hw,hm,hk⟩ := Upper.normalized_count hp hn hr hr1 hrad hnE
  obtain rfl := le_antisymm hk hm
  obtain ⟨π,hπ,heq⟩ := Ball.scale hp hr hr1 hrad
  have hne : π ≠ 0 := by
    intro h
    rw [h, Subring.coe_zero, norm_zero] at hπ
    exact hr.ne hπ
  have hneB : B (p ^ (n-2)) ≠ 0 := fun he => hw.1 (congrArg Subtype.val he)
  have hfirst := Winner.record hπ B hneB hw.2.1
  obtain ⟨H,hmon,hdeg,hfac,hgood⟩ := obstruction E hd hπ (dvd_of_eq heq) l hl he
  exact hfirst.nonzero hne (cut_proper zero_lt_one le_rfl) hmon hdeg
    (by rw [digits_power hp]; exact hgood) (hrec _ hfac)

end Expo.Degree
end
