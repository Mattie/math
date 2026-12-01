import Export.Parse
import Lean.Replay

def main (args : List String) : IO Unit := do
  let (path, parseOnly) ← match args with
    | ["--parse-only", path] => pure (path, true)
    | [path] => pure (path, false)
    | _ => throw <| IO.userError "Usage: replay [--parse-only] EXPORT"
  let handle ← IO.FS.Handle.mk path .read
  let exported ← Export.parseStream (.ofHandle handle)
  if parseOnly then
    IO.println "Parse successful."
  else
    let env ← Lean.mkEmptyEnvironment
    -- The kernel adds these three declarations as part of adding `Quot`.
    let declarations := exported.constMap.erase `Quot.mk |>.erase `Quot.lift |>.erase `Quot.ind
    discard <| env.replay declarations
    IO.println s!"Accepted {declarations.size} declarations."
