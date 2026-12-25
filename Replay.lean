import Lean.Replay

/-! Replay the safe Forest declarations against a fresh import of Std.
    This runs independently of the dependency audit in Audit.lean. -/
open Lean

private def localModule (n : Name) := (`Forest).isPrefixOf n

private def verifyFiles (mods : Array Name) : IO Unit := do
  for f in ← (System.FilePath.mk "Forest").walkDir do
    if f.extension == some "lean" then
      let n := (f.withExtension "").components.foldl Name.str Name.anonymous
      unless mods.contains n do throw <| IO.userError s!"Unimported module {n}"

def main : IO Unit := do
  initSearchPath (← findSysroot) [".lake/build/lib/lean"]
  let all ← importModules #[{module := `Forest}] {}
  verifyFiles all.header.moduleNames
  let mut base ← importModules #[{module := `Std}] {} (trustLevel := 0)
  if base.header.moduleNames.any localModule then
    throw <| IO.userError "Forest already present in replay environment"
  let mut total := 0
  let mut copies := 0
  let mut omitted := 0
  for (m, payload) in all.header.moduleNames.zip all.header.moduleData do
    unless localModule m do continue
    let mut batch : Std.HashMap Name ConstantInfo := {}
    for decl in payload.constants do
      if decl.isUnsafe || decl.isPartial then
        unless decl.name.isInternal || (decl.name matches .str _ "_unsafe_rec") do
          throw <| IO.userError s!"Unexpected unsafe or partial constant {decl.name}"
        omitted := omitted + 1
        continue
      if decl.isAxiom then throw <| IO.userError s!"Logical axiom {decl.name} in {m}"
      if base.constants.contains decl.name then
        -- Equation lemmas can be generated in several modules. Use a fresh
        -- name for the extra copy and recheck its original proof and type.
        let .thmInfo t := decl | throw <| IO.userError s!"Duplicate {decl.name}"
        let n := Name.num `ForestReplayProof copies
        batch := batch.insert n (.thmInfo { t with name := n, all := [n] })
        copies := copies + 1
      else
        batch := batch.insert decl.name decl
    let next ← base.replay batch
    for (n, _) in batch do
      unless next.constants.contains n do throw <| IO.userError s!"Replay omitted {n}"
    base := Environment.ofKernelEnv next.toKernelEnv
    total := total + batch.size
    IO.println s!"{m}  {batch.size} safe declarations"
  if total == 0 then throw <| IO.userError "Nothing was replayed"
  IO.println s!"Kernel replay passed. {total} declarations checked, including {copies} repeated theorem proofs."
  IO.println s!"Skipped {omitted} internal unsafe or partial compiler artifacts."
