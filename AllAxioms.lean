import Lean
open Lean

/- Audit the union of the transitive axiom dependencies of all compiled
   constants in every project module, including generated code. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let root := `AntipodalAffinity
  let env ← importModules #[{module := root}] {} 0
  let mut state : CollectAxioms.State := {}
  let mut count := 0
  let mut mods := 0
  let mut helpers := 0
  for mod in env.header.moduleNames do
    unless root.isPrefixOf mod do continue
    let (m, _) ← readModuleData (← findOLean mod)
    IO.println s!"{mod}  {m.constants.size}"
    mods := mods + 1
    for c in m.constants do
      unless (env.toKernelEnv.find? c.name).isSome do
        throw <| IO.userError s!"Missing constant {c.name}"
      if c matches .axiomInfo _ then
        throw <| IO.userError s!"Project axiom {c.name}"
      if c.isPartial || c.isUnsafe then
        unless c.isPartial && c.name.toString.endsWith "._unsafe_rec" do
          throw <| IO.userError s!"Unexpected partial or unsafe declaration {c.name}"
        IO.println s!"Generated recursion helper included in scan  {c.name}"
        helpers := helpers + 1
      state := (((CollectAxioms.collect c.name).run env).run state).2
      count := count + 1
  if mods == 0 || count == 0 then throw <| IO.userError "No project declarations found"
  IO.println s!"Scanned {count} constants in {mods} modules including {helpers} recursion helpers."
  IO.println s!"Combined transitive axiom set  {state.axioms}"
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throw <| IO.userError s!"Unexpected axiom {ax}"
  IO.println "PASS"
