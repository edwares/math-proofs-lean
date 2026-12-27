/-
Local checkpointed replay for C(15,8,4). Uses Lean.Kernel.Environment.replay,
the same kernel operation as the pinned check_lean.lean. The caller must verify
the base receipts and the exact partition of all proof modules.
-/
import Lean.Replay
import Lean.Data.Json
open Lean

def isProofModule (module : Name) : Bool :=
  (`LeapsInBounds.Proofs).isPrefixOf module

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let initNames := args.takeWhile (· != "--targets")
  let targets := ((args.drop initNames.length).drop 1).map String.toName
  unless !targets.isEmpty && targets.all isProofModule && targets.Nodup do
    throw <| IO.userError "Expected distinct proof module names"
  -- Load the base before requesting any target. The second import shares
  -- only the files already read for the first. No proof code is initialized.
  let initial : Array Import := (initNames.map fun n => {module := n.toName}).toArray
  let more : Array Import := (targets.map fun n => {module := n}).toArray
  let (base, env) ← withImporting do
    let (_, first) ← (importModulesCore initial).run
    let base ← finalizeImport first initial {} 0 false false
    let (_, second) ← (importModulesCore more).run first
    let env ← finalizeImport second (initial ++ more) {} 0 false false
    pure (base, env)
  for m in env.header.moduleNames do
    unless targets.contains m || (base.getModuleIdx? m).isSome do
      throw <| IO.userError s!"Unlisted import {m}"
  let previous := base.header.moduleNames.filter isProofModule
  if previous.any targets.contains then
    throw <| IO.userError "A target was imported into its own base"
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  let mut modules : Array (String × Nat) := #[]
  let mut auxiliary : Array String := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    if targets.contains m then
      unless data.constNames.size == data.constants.size do
        throw <| IO.userError s!"Malformed module {m}"
      modules := modules.push (m.toString, data.constNames.size)
      for n in data.constNames, ci in data.constants do
        if n != ci.name then throw <| IO.userError s!"Wrong constant name {n}"
        if let .axiomInfo _ := ci then throw <| IO.userError s!"Proof module axiom {n}"
        if ci.isUnsafe || ci.isPartial then auxiliary := auxiliary.push n.toString
        newConstants := newConstants.insert n ci
  unless modules.size == targets.length do throw <| IO.userError "Missing proof module"
  let checked ← base.toKernelEnv.replay newConstants
  for (n, ci) in newConstants do
    unless ci.isUnsafe || ci.isPartial || (checked.find? n).isSome do
      throw <| IO.userError s!"Absent kernel declaration {n}"
  IO.println (Json.mkObj [
    ("modules",toJson modules), ("base",toJson (previous.map Name.toString)),
    ("names",toJson newConstants.size), ("auxiliary",toJson auxiliary)]).compress
  return 0
