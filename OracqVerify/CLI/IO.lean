module

public import OracqVerify.RIR.Syntax

/-! Decode a serialized program and write a CLI result or error. -/

set_option warningAsError true

public section

namespace OracqVerify.CLI

open Lean OracqVerify.RIR

def report (result : Except String Json) : IO UInt32 := do
  match result with
  | .ok output =>
    IO.println output.compress
    return 0
  | .error reason =>
    IO.eprintln reason
    return 1

/-- File and decoding failures use the same CLI error channel as rejected certificates. -/
def reportCheck (check : IO (Except String Json)) : IO UInt32 := do
  try
    report (← check)
  catch error =>
    report (.error (toString error))

def parseProgram (contents : String) : Except String Program := do
  Program.fromJson (← Json.parse contents)

end OracqVerify.CLI
