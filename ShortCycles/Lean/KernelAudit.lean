import Lean
import LeanChecker.Replay
open Lean

/- Collect exactly what is needed to replay each target. For inductive
families the constructors and all mutual members travel together. -/
def collectClosure (env : Environment) (root : Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut pending := [root]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if cs.contains n then continue
    let some ci := env.find? n | throw <| IO.userError s!"missing {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"unsafe or partial declaration {n}"
    cs := cs.insert n ci
    if let .axiomInfo _ := ci then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"unapproved axiom {n}"
    if let .inductInfo i := ci then
      pending := i.ctors ++ i.all ++ pending
    if let .ctorInfo i := ci then pending := i.induct :: pending
    for dep in ci.getUsedConstantsAsSet do pending := dep :: pending
  return cs

def main (args : List String) : IO Unit := do
  let mod :: names := args | throw <| IO.userError "usage: MODULE THEOREM..."
  if names.isEmpty then throw <| IO.userError "no targets"
  initSearchPath (← findSysroot)
  let env ← Lean.importModules #[{module := mod.toName}] {} 0
  let mut bundle : Std.HashMap Name ConstantInfo := {}
  for nm in names do
    let n := nm.toName
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"not a theorem: {n}"
    let cs ← collectClosure env n
    let axs := cs.toList.filterMap fun (_,ci) => match ci with
      | .axiomInfo a => some a.name
      | _ => none
    IO.println s!"{n}: {cs.size} declarations, axioms {axs}"
    for (k,c) in cs.toList do bundle := bundle.insert k c
  IO.println s!"Replaying {bundle.size} declarations from scratch at trust level 0"
  (← IO.getStdout).flush
  let checked ← (← mkEmptyEnvironment 0).replay' bundle
  for (k,_) in bundle.toList do
    unless (checked.toKernelEnv.find? k).isSome do throw <| IO.userError s!"missing: {k}"
  for nm in names do
    let n := nm.toName
    let some (.thmInfo t) := env.find? n | throw <| IO.userError s!"missing {n}"
    let some (.thmInfo t') := checked.toKernelEnv.find? n | throw <| IO.userError s!"not replayed: {n}"
    unless t.type == t'.type && t.value == t'.value do
      throw <| IO.userError s!"replay mismatch: {n}"
    IO.println s!"PASS fresh kernel: {n}"
