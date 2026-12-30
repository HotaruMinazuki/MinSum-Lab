import Lean.Replay

/-!
Lean 4.19.0 verification pass. Load exactly the imports of a single
file into a fresh environment. Send its declarations back through
the kernel using Lean.Environment.replay. This uses the same kernel
as the compiler, separately from elaboration.
-/
open Lean

def readLocal (name : Name) : IO ModuleData := do
  let file ← findOLean name
  let (data, _) ← readModuleData file
  return data

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let names := args.map String.toName
  if names.isEmpty then throw (IO.userError "expected local proof module names")
  let mut imports := #[]
  let mut localDecls : Std.HashMap Name ConstantInfo := {}
  let mut shared := 0
  let mut generated := 0
  for mod in names.take 1 do
    let data ← readLocal mod
    for dep in data.imports do
      if !dep.runtimeOnly then
        if !(names.contains dep.module) && dep.module != `Init && dep.module != `Std &&
            dep.module.getRoot != `Mathlib then
          throw (IO.userError s!"unlisted dependency {dep.module} of {mod}")
        imports := imports.push dep
    for info in data.constants do
      if let .axiomInfo ax := info then
        if !ax.isUnsafe then throw (IO.userError s!"local logical axiom {info.name} in {mod}")
      if info.getUsedConstantsAsSet.contains `sorryAx then
        throw (IO.userError s!"unfinished term {info.name} in {mod}")
      if info.isUnsafe || info.isPartial then
        generated := generated+1
        continue
      if let some old := localDecls[info.name]? then
        if old.type != info.type || old.value? true != info.value? true then throw (IO.userError s!"conflicting declaration {info.name}")
        shared := shared+1
      localDecls := localDecls.insert info.name info
  let env ← importModules imports {} (trustLevel := 0)
  for (n, _) in localDecls.toList do
    if env.contains n then throw (IO.userError s!"unexpected preloaded declaration {n}")
  let checked ← env.replay localDecls
  let mut safe := 0
  let mut theorems := 0
  for (n, info) in localDecls.toList do
    if !info.isUnsafe && !info.isPartial then
      if !(checked.contains n) then throw (IO.userError s!"missing declaration {n}")
      if let .thmInfo _ := info then theorems := theorems+1
      safe := safe+1
  IO.println s!"REPLAY {args.headD ""} {safe} {theorems} {shared} {generated}"
