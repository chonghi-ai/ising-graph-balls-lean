import IsingGraphBalls_B31
import Integration21
import Integration22
import Integration23
import Integration24
import Integration25
import Integration26
import Integration27
import Integration28
import Integration29
import Integration30
import Integration31
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
open Lean
set_option autoImplicit false

-- Reject unexpected axioms, including those used by generated or private constants.
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftTermElabM do
  let e ← getEnv
  let localKey := fun k =>
    match e.getModuleIdxFor? k with
    | none => false
    | some i =>
      let modName := e.header.moduleNames[i.toNat]!.toString
      modName.startsWith "IsingGraphBalls_B" || modName.startsWith "Integration"
  let mut records : Array Json := #[]
  for (n,ci) in e.constants do
    unless localKey n do continue
    let some i := e.getModuleIdxFor? n | throwError "Unknown module for {n}"
    if ci.isAxiom then throwError "Project axiom {n}"
    let ax ← collectAxioms n
    unless ax.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axiom in {n} {ax}"
    let deps := ci.getUsedConstantsAsSet.toList.filter localKey
    let typ := ci.type.getUsedConstants.filter localKey
    let user := (privateToUserName n).toString
    let pp ← if ci.isTheorem && !user.contains "._" then do
        pure ((← Lean.Meta.ppExpr ci.type).pretty 135)
      else pure ""
    records := records.push (Json.mkObj [
      ("name",toJson n.toString),("user",toJson user),
      ("module",toJson e.header.moduleNames[i.toNat]!.toString),
      ("theorem",toJson ci.isTheorem),("axioms",toJson (ax.map fun a => a.toString)),
      ("deps",toJson (deps.map fun k => k.toString)),
      ("in_type",toJson (typ.map fun k => k.toString)),("type",toJson pp)])
  IO.FS.writeFile "inventory.json" (Json.arr records).compress
  logInfo m!"Checked {records.size} project constants, including generated and private declarations."
