import Comparator.Compare

private def standardAxioms := #[`propext, `Quot.sound, `Classical.choice]

private def primitives := #[
  `Quot, `Quot.mk, `Quot.lift, `Quot.ind,
  `Nat.add, `Nat.sub, `Nat.mul, `Nat.pow, `Nat.gcd, `Nat.div, `Nat.mod, `Nat.beq,
  `Nat.ble, `Nat.land, `Nat.lor, `Nat.xor, `Nat.shiftLeft, `Nat.shiftRight,
  `String.ofList, `Char.ofNat, `List, `eagerReduce, `Nat, `String, `String.mk,
  `Char, `optParam, `autoParam, `semiOutParam, `outParam]

def main (args : List String) : IO Unit := do
  let target := `SquareSine.limit
  let targets := #[target] ++ standardAxioms
  if args == ["--targets"] then
    for name in targets ++ primitives do
      IO.println name
    return
  let (challengePath, solutionPath, proofOnly) ← match args with
    | [challengePath, solutionPath] => pure (challengePath, solutionPath, false)
    | ["--proof-only", challengePath, solutionPath] => pure (challengePath, solutionPath, true)
    | _ => throw <| IO.userError "Usage: compare [--proof-only] CHALLENGE SOLUTION"
  let challenge ← Export.parseStream (.ofHandle (← IO.FS.Handle.mk challengePath .read))
  let solution ← Export.parseStream (.ofHandle (← IO.FS.Handle.mk solutionPath .read))
  -- A proof-only export can omit kernel primitives that the proof never references.
  let comparisonPrimitives := if proofOnly then primitives.filter (solution.constMap.contains ·) else primitives
  IO.ofExcept <| Comparator.compareAt challenge solution targets #[] comparisonPrimitives
  IO.ofExcept <| Comparator.checkAxioms solution #[target] #[] standardAxioms
  IO.println "Comparator matched SquareSine.limit and the standard axioms."
