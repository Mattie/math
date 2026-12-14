import Comparator
import Export.Parse

def readExport (file : String) : IO Export.ExportedEnv := do
  let h ← IO.FS.Handle.mk file .read
  Export.parseStream (.ofHandle h)

def main (args : List String) : IO Unit := do
  let [a,b] := args | throw <| IO.userError "expected two exports"
  let ch ← readExport a
  let sol ← readExport b
  let names := #[`paper_first, `paper_second]
  let legal := #[`propext, `Quot.sound, `Classical.choice]
  let primitives := #[`Nat.add, `Nat.sub, `Nat.mul, `Nat.pow, `Nat.gcd, `Nat.div, `Nat.mod,
    `Nat.beq, `Nat.ble, `Nat.land, `Nat.lor, `Nat.xor, `Nat.shiftLeft, `Nat.shiftRight,
    `String.ofList, `Char.ofNat, `List, `eagerReduce, `Nat, `String, `String.mk, `Char,
    `optParam, `autoParam, `semiOutParam, `outParam]
  IO.ofExcept <| Comparator.compareAt ch sol (names ++ legal) #[] primitives
  IO.ofExcept <| Comparator.checkAxioms sol names #[] legal
  IO.println "Matched paper_first and paper_second, no definition holes. Axiom policy passed."
