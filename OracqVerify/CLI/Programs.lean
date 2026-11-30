module

import OracqVerify.CLI.IO
import OracqVerify.RIR.OriginIR
import OracqVerify.RIR.ScopedSourceLink
import OracqVerify.RIR.SourceLink
import OracqVerify.RIR.SourceSemantics
import OracqVerify.Verification.ReversibleFrame

/-! Command handlers for resolving RIR, checking translations and validating links. -/

set_option warningAsError true

public section

namespace OracqVerify.CLI

open Lean OracqVerify.RIR

private def encodeResolved : ResolvedInstruction → Json
  | .unary gate wires =>
    let fields := [("op", toJson (gateName gate)), ("wires", toJson wires)]
    match gateAngle gate with
    | .null => Json.mkObj fields
    | angle => Json.mkObj (("angle", angle) :: fields)
  | .gphase angle => Json.mkObj [("op", toJson "gphase"), ("angle", .num angle)]
  | .xor source target =>
    Json.mkObj [("op", toJson "xor"), ("source", toJson source), ("target", toJson target)]
  | .addConst wires amount =>
    Json.mkObj [("op", toJson "add_const"), ("wires", toJson wires), ("amount", toJson amount)]
  | .load bank address data => Json.mkObj [("op", toJson "load"), ("bank", toJson bank.name),
      ("address", toJson address), ("data", toJson data)]
  | .query slot arguments banks => Json.mkObj [("op", toJson "query"), ("slot", toJson slot),
      ("arguments", toJson arguments), ("banks", toJson (banks.map Resource.name))]
  | .controlled guard instruction => Json.mkObj [("op", toJson "control"),
      ("wires", toJson guard.wires), ("value", toJson guard.value),
      ("instruction", encodeResolved instruction)]
  | .adjoint instruction =>
    Json.mkObj [("op", toJson "adjoint"), ("instruction", encodeResolved instruction)]

private def encodeScopedModule (m : ScopedModule) : Json :=
  let banks := m.banks.map fun bank => Json.mkObj [("name", toJson bank.name),
    ("address_width", toJson bank.type.addressWidth), ("data_width", toJson bank.type.dataWidth)]
  Json.mkObj [("name", toJson m.name), ("public_wires", toJson m.publicWires),
    ("local_wires", toJson m.localWires), ("peak_local_wires", toJson m.peakLocals),
    ("banks", toJson banks), ("supports_controlled", toJson m.supportsControlled),
    ("supports_adjoint", toJson m.supportsAdjoint),
    ("instructions", toJson (m.body.map (List.map encodeResolved)))]

private def resolveJson (text : String) : Except String Json := do
  let program ← Program.fromJson (← Json.parse text)
  if program.modules.any (fun m => !m.locals.isEmpty) then
    let resolved ← program.resolveScoped
    return Json.mkObj [("mode", toJson "scoped"), ("entry", toJson resolved.entry),
      ("wire_count", toJson resolved.entryWires), ("peak_local_wires", toJson resolved.peakLocals),
      ("modules", toJson (resolved.modules.map encodeScopedModule))]
  let resolved ← program.resolve
  return Json.mkObj [("wire_count", toJson resolved.wireCount),
    ("instructions", .arr (resolved.instructions.toArray.map encodeResolved))]

def resolveFile (path : String) : IO UInt32 := reportCheck do
  pure (resolveJson (← IO.FS.readFile path))

def checkSource (path : String) : IO UInt32 := reportCheck do
  let source := parseProgram (← IO.FS.readFile path)
  pure (do
    let cert ← SourceSemantics.certify (← source)
    return Json.mkObj [("verified", toJson true), ("mode", toJson "source"),
      ("modules", toJson cert.resolved.modules.length), ("wires", toJson cert.resolved.entryWires)])

def checkOriginIR (path targetPath : String) : IO UInt32 := reportCheck do
  let source := parseProgram (← IO.FS.readFile path)
  let contents ← IO.FS.readFile targetPath
  pure (do
    let cert ← OriginIR.checkFlat (← source) contents
    return Json.mkObj [("verified", toJson true), ("mode", toJson "originir"),
      ("wires", toJson cert.targetTrace.wireCount)])

def checkOriginIRWorkspace (path targetPath imagePath : String) : IO UInt32 := reportCheck do
  let source := parseProgram (← IO.FS.readFile path)
  let contents ← IO.FS.readFile targetPath
  let image := Json.parse (← IO.FS.readFile imagePath)
  pure (do
    let cert ← OriginIR.checkWorkspace (← source) contents (← image)
    return Json.mkObj [("verified", toJson true), ("mode", toJson "originir-workspace"),
      ("public_wires", toJson cert.original.graph.entryWires),
      ("physical_wires", toJson cert.exported.graph.entryWires)])

private def decodeCapturePlan (json : Json) : Except String CapturePlan := do
  let entries ← json.getObj?
  entries.toList.mapM fun (slot, value) => do
    let actuals ← value.getArr?
    let layout ← actuals.toList.mapM fun item =>
      match item with
      | .num _ => BankActual.original <$> item.getNat?
      | _ => do
        let name ← item.getObjValAs? String "name"
        let address ← item.getObjValAs? Nat "address_width"
        let data ← item.getObjValAs? Nat "data_width"
        return BankActual.captured ⟨name, ⟨address, data⟩⟩
    return (slot, layout)

private def decodeScopedCapturePlan (json : Json) : Except String ScopedCapturePlan := do
  let entries ← json.getObj?
  entries.toList.mapM fun (caller, plans) => return (caller, ← decodeCapturePlan plans)

def checkLinkFiles (openPath boundPath : String) (planPath : Option String) : IO UInt32 := reportCheck do
  let source := parseProgram (← IO.FS.readFile openPath)
  let bound := parseProgram (← IO.FS.readFile boundPath)
  let plan ← match planPath with
    | some path => pure ((Json.parse (← IO.FS.readFile path)) >>= decodeCapturePlan)
    | none => pure (.ok [])
  pure (do
    let link ← verifySourceLink (← source) (← bound) (← plan)
    let implementations := link.placed.map fun (site, word) => Json.mkObj [
      ("call", encodeResolved (.query site.name site.arguments site.banks)),
      ("implementation", toJson (word.map encodeResolved))]
    return Json.mkObj [("mode", toJson "structural-link"),
      ("wire_count", toJson link.boundary.wireCount),
      ("closed_instructions", toJson link.closed.instructions.length),
      ("implementations", toJson implementations)])

def checkScopedLinkFiles (openPath boundPath : String) (planPath : Option String) :
    IO UInt32 := reportCheck do
  let source := parseProgram (← IO.FS.readFile openPath)
  let bound := parseProgram (← IO.FS.readFile boundPath)
  let plan ← match planPath with
    | some path => pure ((Json.parse (← IO.FS.readFile path)) >>= decodeScopedCapturePlan)
    | none => pure (.ok [])
  pure (do
    let link ← verifyScopedSourceLink (← source) (← bound) (← plan)
    return Json.mkObj [("mode", toJson "structural-scoped-link"),
      ("wire_count", toJson link.exposed.entryWires),
      ("slots", toJson (scopedSlots link.caller)),
      ("caller", toJson (link.exposed.modules.map encodeScopedModule)),
      ("bound", toJson (link.closed.modules.map encodeScopedModule))])

def checkReversibleFrame (program image maxWires : String) : IO UInt32 := reportCheck do
  let source ← IO.FS.readFile program
  let contents ← IO.FS.readFile image
  pure (do
    let some limit := maxWires.toNat? | throw "Invalid enumeration limit"
    let cert ← OracqVerify.Verification.ReversibleFrame.certify (← parseProgram source)
      (← Json.parse contents) limit
    return Json.mkObj [("mode", toJson "reversible-frame"),
      ("definitions", toJson cert.graph.modules.length),
      ("public_wires", toJson cert.graph.entryWires), ("peak_local_wires", toJson cert.graph.peakLocals),
      ("max_enumerated_wires", toJson limit)])

end OracqVerify.CLI
