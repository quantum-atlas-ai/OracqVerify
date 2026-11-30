module

public import OracqVerify.Generators.Registry
public import OracqVerify.RIR.ScopedSourceLink
public import OracqVerify.RIR.ScopedSubgraph
public import OracqVerify.Verification.ReversibleFrame
public import OracqVerify.RIR.SourceLink
import OracqVerify.CLI.IO
import OracqVerify.CLI.Programs
import OracqVerify.CLI.CaseStudies

set_option warningAsError true

public section

open Lean OracqVerify.CLI OracqVerify.Generators OracqVerify.RIR

private def usage : String :=
  "Usage:\n" ++
  "  oracq-verify list\n" ++
  "  oracq-verify generate <theorem> <arguments>\n" ++
  "  oracq-verify resolve <file>\n" ++
  "  oracq-verify check-source <program-file>\n" ++
  "  oracq-verify check-originir <program-file> <originir-file> [<snapshot-file>]\n" ++
  "  oracq-verify check-grover <gate|qram> <open-file> <bound-file> <snapshot-file> [<iterations>]\n" ++
  "  oracq-verify check-grover-wide <gate|qram> <width> <iterations> <open-file> <bound-file> <snapshot-file>\n" ++
  "  oracq-verify check-approx-phase <open-file> <bound-file> <reference-angle> <rounds> <error-limit>\n" ++
  "  oracq-verify check-replacement sparse <gate|qram> <open-file> <bound-file> <snapshot-file>\n" ++
  "  oracq-verify check-replacement lchs <baseline-file> <candidate-file>\n" ++
  "  oracq-verify check-lchs-components <program-file>\n" ++
  "  oracq-verify check-lchs-link <open-file> <bound-file> [<bound-file> ...]\n" ++
  "  oracq-verify check-lchs-wide <data-width> <open-file> <bound-file> [<bound-file> ...]\n" ++
  "  oracq-verify check-replacement amplification <open-file> <bound-file> <input-file>\n" ++
  "  oracq-verify check-link <open-file> <bound-file> [<capture-plan-file>]\n" ++
  "  oracq-verify check-scoped-link <open-file> <bound-file> [<scoped-capture-plan-file>]\n" ++
  "  oracq-verify check-reversible-frame <program-file> <image-file> <max-enumerated-wires>\n" ++
  "  oracq-verify verify <theorem> <open-file> <arguments>\n" ++
  "  oracq-verify verify-bound <theorem> <open-file> <bound-file> <parameter> [<memory-file>]"

private def verifyBoundFiles (theoremName openPath boundPath parameter : String)
    (memoryPath : Option String) : IO UInt32 := reportCheck do
  let openText ← IO.FS.readFile openPath
  let boundText ← IO.FS.readFile boundPath
  let memoryText ← match memoryPath with
    | some path => IO.FS.readFile path
    | none => pure "{}"
  pure (do
    let original ← parseProgram openText
    let bound ← parseProgram boundText
    let memory ← Json.parse memoryText
    verifyBound theoremName [parameter] original bound memory)

def main (args : List String) : IO UInt32 := do
  match args with
  | ["list"] =>
    for entry in registry do
      IO.println s!"{entry.theoremName} {entry.usage}"
    return 0
  | "generate" :: theoremName :: parameters =>
    report ((generate theoremName parameters).map Program.toJson)
  | ["resolve", path] =>
    resolveFile path
  | ["check-source", path] =>
    checkSource path
  | ["check-originir", path, targetPath] =>
    checkOriginIR path targetPath
  | ["check-originir", path, targetPath, imagePath] =>
    checkOriginIRWorkspace path targetPath imagePath
  | ["check-grover", variant, openPath, boundPath, memoryPath] =>
    verifyGroverFiles variant openPath boundPath memoryPath 1
  | ["check-grover", variant, openPath, boundPath, memoryPath, count] =>
    match count.toNat? with
    | some iterations =>
      if 0 < iterations then verifyGroverFiles variant openPath boundPath memoryPath iterations
      else report (.error "Grover requires a positive iteration count")
    | none => report (.error "Grover requires a positive iteration count")
  | ["check-grover-wide", variant, width, count, openPath, boundPath, snapshotPath] =>
    verifyWideGrover variant width count openPath boundPath snapshotPath
  | ["check-approx-phase", sourcePath, boundPath, angle, rounds, limit] =>
    verifyApproxPhase sourcePath boundPath angle rounds limit
  | ["check-replacement", "sparse", variant, openPath, boundPath, imagePath] =>
    checkSparseReplacement variant openPath boundPath imagePath
  | ["check-replacement", "lchs", baselinePath, candidatePath] =>
    checkLCHSReplacement baselinePath candidatePath
  | ["check-lchs-components", path] =>
    checkLCHSComponents path
  | "check-lchs-wide" :: width :: openPath :: first :: rest =>
    verifyWideLCHS width openPath (first :: rest)
  | "check-lchs-link" :: openPath :: first :: rest =>
    checkLCHSLink openPath first rest
  | ["check-replacement", "amplification", openPath, boundPath, inputPath] =>
    checkAmplificationReplacement openPath boundPath inputPath
  | ["check-link", openPath, boundPath] =>
    checkLinkFiles openPath boundPath none
  | ["check-link", openPath, boundPath, planPath] =>
    checkLinkFiles openPath boundPath (some planPath)
  | ["check-scoped-link", openPath, boundPath] =>
    checkScopedLinkFiles openPath boundPath none
  | ["check-scoped-link", openPath, boundPath, planPath] =>
    checkScopedLinkFiles openPath boundPath (some planPath)
  | ["check-reversible-frame", program, image, maxWires] =>
    checkReversibleFrame program image maxWires
  | "verify" :: theoremName :: path :: parameters =>
    reportCheck do
      pure ((parseProgram (← IO.FS.readFile path)).bind (verify theoremName parameters))
  | ["verify-bound", theoremName, openPath, boundPath, parameter] =>
    verifyBoundFiles theoremName openPath boundPath parameter none
  | ["verify-bound", theoremName, openPath, boundPath, parameter, memory] =>
    verifyBoundFiles theoremName openPath boundPath parameter (some memory)
  | _ =>
    IO.eprintln usage
    return 1
