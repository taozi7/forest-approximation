import Forest
import Lean

/-! Check transitive axiom dependencies of the project's theorems.
    Run this file after a clean build. No additional library is needed. -/

open Lean

#check Forest.four_thirds
#check Forest.Eight.eight_vertex
#check Forest.Eight.sharp_for_all_choices

#print axioms Forest.Graph.cuts_iff
#print axioms Forest.Graph.closed_scan
#print axioms Forest.Graph.lifetime
#print axioms Forest.Rows.tree_witness
#print axioms Forest.four_thirds
#print axioms Forest.Example.cert
#print axioms Forest.Eight.eight_vertex
#print axioms Forest.Eight.sharp_for_all_choices

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut modules := 0
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    if mod == `Forest || mod.toString.startsWith "Forest." then
      modules := modules + 1
      for decl in data.constNames do
        let some ci := env.find? decl | throwError "missing declaration {decl}"
        -- The compiler creates unsafe code-generation stubs for specialized
        -- functions. Only logical declarations can serve as proof premises.
        -- The dependency traversal below still checks every theorem.
        if ci.isAxiom && !ci.isUnsafe then
          throwError "unexpected axiom declared in {mod}: {decl}"
        if ci.isTheorem then
          count := count + 1
          for ax in ← collectAxioms decl do
            unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
              throwError "unexpected axiom in {decl}: {ax}"
  if count == 0 || modules < 11 then throwError "incomplete import of Forest"
  logInfo m!"Axiom audit passed for {count} theorem declarations in {modules} project modules."
