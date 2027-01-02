module

public import Init

@[expose] public section

/-! An input letter contributes two equal ternary digits, low end first. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Paired

def coefficient : List Bool → Int
  | [] => 0
  | b::w => 8 * (b.toNat : Int) + 9 * coefficient w

end Erdos406Runs.Intervals.Paired
