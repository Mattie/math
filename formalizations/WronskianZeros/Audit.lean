import Paper
import TheoremTwo

theorem paper_first (p n : ℕ) [Fact p.Prime] (α : ℝ) (hn : 2 ≤ n) (ha : 0 < α) :
    Paper.first p n α := Multiplicity.geometric_one p n α hn ha

theorem paper_second (p : ℕ) [Fact p.Prime] (α : ℝ) (ha : 0 < α) :
    Paper.second p α := Multiplicity.geometric_two p α ha

#print axioms paper_first
#print axioms paper_second
#check @Multiplicity.theorem_one
#print axioms Multiplicity.theorem_one
#check @Multiplicity.theorem_two
#print axioms Multiplicity.theorem_two
#check @Multiplicity.geometric_one
#print axioms Multiplicity.geometric_one
#check @Multiplicity.geometric_two
#print axioms Multiplicity.geometric_two
#check @Multiplicity.geometric_counts
#print axioms Multiplicity.geometric_counts
#check @Multiplicity.polynomial_reduction
#print axioms Multiplicity.polynomial_reduction
#print Multiplicity.HasZeros
#print Multiplicity.value
#print Multiplicity.ConvergesOn
#print Multiplicity.weight
#print Multiplicity.geometricCounts
#print Multiplicity.scores
#print Multiplicity.saving
#print Multiplicity.wr
#print Multiplicity.theoremOne
#print Multiplicity.theoremTwo
#print Multiplicity.estimate
#print Multiplicity.sharp
