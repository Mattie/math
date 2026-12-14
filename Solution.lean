module

public import Paper
public import TheoremTwo

@[expose] public section

theorem paper_first (p n : ℕ) [Fact p.Prime] (α : ℝ) (hn : 2 ≤ n) (ha : 0 < α) :
    Paper.first p n α := Multiplicity.geometric_one p n α hn ha

theorem paper_second (p : ℕ) [Fact p.Prime] (α : ℝ) (ha : 0 < α) :
    Paper.second p α := Multiplicity.geometric_two p α ha
