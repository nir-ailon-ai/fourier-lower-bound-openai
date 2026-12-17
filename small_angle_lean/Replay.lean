import Lean.CoreM
import Lean.Replay

/-!
Replay the local modules together over a fresh environment containing
only their external imports. As in Lean's LeanChecker.lean, use the final
data part of each compiled module to include private declarations.
This avoids loading the same mathlib environment for each project file.
-/

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut externalImports : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut modules : NameSet := {}
  for arg in args do
    let mod := arg.toName
    let file ← findOLean mod
    let mut paths := #[file]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let f := level.adjustFileName file
      if ← f.pathExists then paths := paths.push f
    let parts ← readModuleDataParts paths
    let some first := parts[0]? | throw <| IO.userError s!"Empty module {mod}"
    let some last := parts.back? | throw <| IO.userError "No final part"
    modules := modules.insert mod
    for i in first.1.imports do
      if !(`FourierLowerBound).isPrefixOf i.module && !externalImports.any (·.module == i.module) then
        externalImports := externalImports.push {module := i.module}
    for ci in last.1.constants do
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Project axiom {ci.name}"
      cs := cs.insert ci.name ci
  let target := `FourierLowerBound.V2.physical_one_twelfth
  unless cs.contains target do throw <| IO.userError "The main theorem was not supplied."
  IO.println s!"Replaying {cs.size} declarations from {modules.size} modules."
  let (_, s) ← importModulesCore externalImports |>.run
  let env ← finalizeImport s externalImports {} 0 false false (isModule := true)
  for (n, _) in cs do
    if env.contains n then
      throw <| IO.userError s!"A project declaration is already present in the base environment: {n}"
  let checked ← env.toKernelEnv.replay cs
  unless checked.find? target |>.isSome do
    throw <| IO.userError "The replay did not produce the main theorem."
  IO.println s!"Lean kernel replay passed, including {target}."
