module

import OracqVerify.CLI.IO
import OracqVerify.Verification.Grover
import OracqVerify.Verification.WideGroverBinding
import OracqVerify.Verification.ApproximatePhase
import OracqVerify.Verification.SparseBlockReplacement
import OracqVerify.Verification.LCHSLink
import OracqVerify.Verification.WideLCHS
import OracqVerify.Verification.AmplificationReplacement

/-! Command handlers for the Grover, phase, block-encoding and amplification certificates. -/

set_option warningAsError true

public section

namespace OracqVerify.CLI

open Lean OracqVerify.RIR

private def widthPredecessor (value : String) : Except String Nat := do
  match value.toNat? with
  | some (n+1) => pure n
  | _ => throw "Expected a positive width"

def verifyGroverFiles (variant openPath boundPath memoryPath : String)
    (iterations : Nat) : IO UInt32 := reportCheck do
  let source := parseProgram (← IO.FS.readFile openPath)
  let bound := parseProgram (← IO.FS.readFile boundPath)
  let image := Json.parse (← IO.FS.readFile memoryPath)
  pure (do
    let implementation : OracqVerify.Verification.Grover.Implementation ←
      match variant with
      | "gate" => .ok .gate
      | "qram" => .ok .qram
      | _ => .error "Expected the Grover implementation to be gate or qram"
    let _ ← OracqVerify.Verification.Grover.certifyAt (← source) (← bound) (← image) implementation 3 iterations
    return Json.mkObj [("mode", toJson "grover"), ("implementation", toJson variant),
      ("marked_address", toJson (3 : Nat)), ("iterations", toJson iterations),
      ("success_probability", toJson (if iterations == 1 then "1" else s!"sin^2((2*{iterations}+1)*pi/6)")),
      ("qram_reads", toJson (if implementation.isQram then 2 * iterations else 0))])

def verifyWideGrover (variant width count openPath boundPath snapshotPath : String) : IO UInt32 := reportCheck do
  let source := parseProgram (← IO.FS.readFile openPath)
  let bound := parseProgram (← IO.FS.readFile boundPath)
  let image := Json.parse (← IO.FS.readFile snapshotPath)
  pure (do
    let w ← widthPredecessor width
    let some iterations := count.toNat? | throw "Expected a positive iteration count"
    let impl : OracqVerify.Verification.WideGrover.Implementation ←
      match variant with
      | "gate" => pure .gate
      | "qram" => pure .qram
      | _ => throw "Expected gate or qram"
    let cert ← OracqVerify.Verification.WideGrover.certify (← source) (← bound) (← image) w iterations impl
    return Json.mkObj [("verified", toJson true), ("mode", toJson "grover-wide"),
      ("implementation", toJson variant), ("address_wires", toJson cert.link.closed.entryWires),
      ("peak_private_wires", toJson cert.link.closed.peakLocals), ("marked_address", toJson (2^w : Nat)),
      ("iterations", toJson iterations), ("qram_reads", toJson (if impl.isQram then 2*iterations else 0)),
      ("success_probability", toJson s!"sin^2((2*{iterations}+1)*arcsin(1/sqrt(2^{w+1})))")])

def verifyApproxPhase (sourcePath boundPath angleText count limitText : String) : IO UInt32 := reportCheck do
  let source ← IO.FS.readFile sourcePath
  let bound ← IO.FS.readFile boundPath
  pure (do
    let .num reference ← Json.parse angleText | throw "Expected a decimal reference angle"
    let .num limit ← Json.parse limitText | throw "Expected a decimal error limit"
    let some rounds := count.toNat? | throw "Expected a positive round count"
    unless 0 < rounds do throw "Expected a positive round count"
    let certificate ← OracqVerify.Verification.ApproximatePhase.certify
      (← parseProgram source) (← parseProgram bound) reference rounds
    let slotError := OracqVerify.Verification.ApproximatePhase.error reference certificate.angle
    let total := OracqVerify.Verification.ApproximatePhase.totalError reference certificate.angle rounds
    unless total ≤ rationalAngle limit do
      throw s!"Linked phase error {total} exceeds the requested limit"
    return Json.mkObj [("verified", toJson true), ("mode", toJson "approx-phase"),
      ("rounds", toJson rounds), ("slot_calls", toJson (2*rounds)),
      ("slot_error", toJson (toString slotError)), ("operator_error", toJson (toString total))])

def verifyWideLCHS (width sourcePath : String) (paths : List String) : IO UInt32 := reportCheck do
  let source := parseProgram (← IO.FS.readFile sourcePath)
  let candidates ← paths.mapM fun path => do
    pure (parseProgram (← IO.FS.readFile path))
  pure (do
    let d ← widthPredecessor width
    let caller ← OracqVerify.Verification.WideLCHS.certifyCaller (← source)
    let candidates ← candidates.mapM fun candidate => do
      let cert ← OracqVerify.Verification.WideLCHS.certify caller (← candidate) d
      return Json.mkObj [("wires", toJson cert.trace.wireCount),
        ("resolved_instructions", toJson cert.trace.instructions.length),
        ("quadrature_error", toJson "1/50")]
    return Json.mkObj [("verified", toJson true), ("mode", toJson "lchs-wide"),
      ("data_wires", toJson (d+1)), ("selector_certificates", toJson 1),
      ("shared_slots", toJson caller.core.slots.toList), ("bindings", toJson candidates)])

def checkSparseReplacement (variant openPath boundPath imagePath : String) : IO UInt32 := reportCheck do
  let caller := parseProgram (← IO.FS.readFile openPath)
  let bound := parseProgram (← IO.FS.readFile boundPath)
  let image := Json.parse (← IO.FS.readFile imagePath)
  pure (do
    unless variant == "gate" || variant == "qram" do throw "Expected the sparse variant gate or qram"
    let _ ← OracqVerify.Verification.SparseBlock.checkReplacement
      (← caller) (← bound) (← image) (variant == "qram")
    return Json.mkObj [("mode", toJson "sparse-block"), ("implementation", toJson variant),
      ("operator_error", toJson "0"), ("target_wires", toJson (2 : Nat)), ("signal_wires", toJson (1 : Nat))])

def checkLCHSReplacement (baselinePath candidatePath : String) : IO UInt32 := reportCheck do
  let baseline := parseProgram (← IO.FS.readFile baselinePath)
  let candidate := parseProgram (← IO.FS.readFile candidatePath)
  pure (do
    let cert ← OracqVerify.Verification.LCHS.checkReplacement (← baseline) (← candidate)
    return Json.mkObj [("mode", toJson "lchs"), ("operator_error", toJson "47/100"),
      ("backend_discrepancy", toJson "1/1000"),
      ("baseline_wires", toJson cert.first.evidence.trace.wireCount),
      ("candidate_wires", toJson cert.second.evidence.trace.wireCount)])

def checkLCHSComponents (path : String) : IO UInt32 := reportCheck do
  let source := parseProgram (← IO.FS.readFile path)
  pure (do
    let cert ← OracqVerify.Verification.LCHS.certifyComponents (← source)
    return Json.mkObj [("verified", toJson true), ("mode", toJson "lchs-components"),
      ("nodes", toJson (4 : Nat)), ("branch_error", toJson "3/200"),
      ("assembly_error", toJson "1/10000000000"), ("quadrature_error", toJson "1/50"),
      ("wires", toJson cert.output.evidence.trace.wireCount)])

def checkLCHSLink (openPath : String) (first : String) (rest : List String) : IO UInt32 := reportCheck do
  let source := parseProgram (← IO.FS.readFile openPath)
  let candidates ← (first :: rest).mapM fun path => do
    return parseProgram (← IO.FS.readFile path)
  pure (do
    let caller ← OracqVerify.Verification.LCHS.certifyOpenAssembly (← source)
    let results ← candidates.mapM fun candidate => do
      let bound ← candidate
      let cert ← OracqVerify.Verification.LCHS.certifyLinkedAssembly caller bound
      return Json.mkObj [("wires", toJson cert.output.trace.wireCount),
        ("quadrature_error", toJson "1/50"), ("assembly_error", toJson "1/10000000000")]
    return Json.mkObj [("verified", toJson true), ("mode", toJson "lchs-link"),
      ("shared_slots", toJson caller.slots.toList), ("selector_certificates", toJson (1 : Nat)),
      ("bindings", toJson results)])

def checkAmplificationReplacement (openPath boundPath inputPath : String) : IO UInt32 := reportCheck do
  let caller := parseProgram (← IO.FS.readFile openPath)
  let bound := parseProgram (← IO.FS.readFile boundPath)
  let input := parseProgram (← IO.FS.readFile inputPath)
  pure (do
    let _ ← OracqVerify.Verification.Amplification.checkReplacement (← caller) (← bound) (← input)
    return Json.mkObj [("mode", toJson "amplification"), ("initial_upper", toJson "31/100"),
      ("success_lower", toJson "97/100")])

end OracqVerify.CLI
