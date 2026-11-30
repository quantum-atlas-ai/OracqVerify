module
import OracqVerify.AlgorithmCircuits.Catalog
import OracqVerify.AlgorithmCircuits.Rir
import OracqVerify.AlgorithmCircuits.WeightedMaxCut

open Lean OracqVerify.AlgorithmCircuits

private def natArg (s : String) : IO Nat :=
  IO.ofExcept (s.toNat?.elim (.error s!"Expected a natural number, got {s}") Except.ok)

private def emit (mode : String) (term : Qatlib.Concepts.CircuitExport.Instance) : IO Unit := do
  match mode with
  | "source" => IO.println term.toJson.compress
  | "rir" => IO.println (← IO.ofExcept (toRIR term)).toJson.compress
  | _ => throw (IO.userError "Expected source or rir")

private def run (args : List String) : IO Unit := do
  match args with
  | ["list"] =>
    let rows := groups.flatMap fun (category,items) => items.map fun a =>
      Json.mkObj [("id",toJson a.id),("category",toJson category),("summary",toJson a.summary)]
    IO.println (toJson rows).pretty
  | ["batch",width,param,path] =>
    let n ← natArg width
    let k ← natArg param
    IO.FS.createDirAll path
    for a in algorithms do
      let term ← IO.ofExcept ((a.instantiate n k).mapError (fun message => s!"{a.id}: {message}"))
      let ir ← IO.ofExcept (toRIR term)
      IO.FS.writeFile (System.FilePath.mk path / (a.id ++ ".source.json")) (term.toJson.compress ++ "\n")
      IO.FS.writeFile (System.FilePath.mk path / (a.id ++ ".rir.json")) (ir.toJson.compress ++ "\n")
  | [mode,"maxcut-qaoa",path] =>
    let content ← IO.FS.readFile path
    emit mode (← IO.ofExcept (Json.parse content >>= maxCutConfig))
  | [mode,id,width,param] =>
    let some a := algorithms.find? (·.id == id) | throw (IO.userError s!"Unknown algorithm {id}")
    let term ← IO.ofExcept (a.instantiate (← natArg width) (← natArg param))
    emit mode term
  | _ => throw (IO.userError "Usage: algorithm-circuits list | source|rir ID N K | source|rir maxcut-qaoa CONFIG | batch N K DIRECTORY")

public def main (args : List String) : IO UInt32 := do
  try
    run args
    return 0
  catch e =>
    IO.eprintln e
    return 1
