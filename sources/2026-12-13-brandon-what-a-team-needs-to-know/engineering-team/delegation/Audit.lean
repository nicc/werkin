import Lean
import Delegation

/-! Audit the actual kernel theorems of every imported project module,
including auxiliary theorems. Report transitive axiom dependencies.
A nonstandard axiom is a hard error. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext,`Classical.choice,`Quot.sound]
  let mut modules := 0
  let mut checked := 0
  let mut ax : NameSet := {}
  for mod in env.header.moduleNames, info in env.header.moduleData do
    if !(`Delegation).isPrefixOf mod then continue
    modules := modules + 1
    for d in info.constants do
      if !d.isTheorem then continue
      let deps ← collectAxioms d.name
      for a in deps do
        unless allowed.contains a do throwError "Unexpected axiom {a} in {d.name}"
        ax := ax.insert a
      checked := checked + 1
      if d.isTheorem && !d.name.isInternal then
        if let some ranges ← findDeclarationRanges? d.name then
          let line := ranges.selectionRange.pos.line
          let uses := String.intercalate "," ((deps.toList.map (·.toString)).mergeSort)
          IO.println s!"DECL|{mod}|{line}|{d.name}|{uses}"
  unless modules > 1 && checked > 0 do throwError "No library loaded"
  IO.println s!"PASS|{modules}|{checked}|{ax.toList}"
