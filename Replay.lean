import Lean
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let root := `AntipodalAffinity
  let mut todo := #[root]
  let mut deps : Array Import := #[]
  let mut groups : Array (Std.HashMap Name ConstantInfo) := #[{}, {}, {}]
  let mut i := 0
  while h : i < todo.size do
    let n := todo[i]
    let (m, _) ← readModuleData (← findOLean n)
    for d in m.imports do
      if root.isPrefixOf d.module then
        unless todo.contains d.module do todo := todo.push d.module
      else
        deps := deps.push d
    let k := if [`AntipodalAffinity.Basic, `AntipodalAffinity.Deficit,
        `AntipodalAffinity.MomentRange].contains n then 0
      else if [`AntipodalAffinity.Stability, `AntipodalAffinity.Weak].contains n then 1
      else 2
    for c in m.constants do
      if c.isPartial && c.name.toString.endsWith "._unsafe_rec" then
        IO.println s!"Compiler helper {c.name}"
        continue
      if c.isUnsafe || c.isPartial || c matches .axiomInfo _ then
        throw <| IO.userError s!"Unexpected declaration {c.name}"
      groups := groups.modify k (·.insert c.name c)
    i := i + 1
  let base ← importModules deps {} 0
  let mut shared := base
  let mut seen : NameSet := {}
  for j in [:3] do
    let cs := groups[j]!.filter fun n _ => !(shared.contains n)
    let checked ← shared.replay cs
    for (n, _) in cs do
      unless (checked.toKernelEnv.find? n).isSome do throw <| IO.userError s!"Missing {n}"
      seen := seen.insert n
    if j == 0 then shared := checked
  IO.println s!"Kernel replay passed for {seen.size} constants from {todo.size} modules"
