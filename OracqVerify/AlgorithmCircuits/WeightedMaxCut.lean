module
public import OracqVerify.AlgorithmCircuits.Variational

public section
namespace OracqVerify.AlgorithmCircuits
open Lean Variational

private def rational (j : Json) : Except String Rat := do
  let numerator ← j.getObjValAs? Int "num"
  let denominator ← j.getObjValAs? Nat "den"
  if denominator == 0 then throw "A rational denominator must be positive"
  return (numerator : Rat) / denominator

/-- Input for static generation on arbitrary weighted graphs and user-supplied QAOA schedules. -/
def maxCutConfig (j : Json) : Except String Qatlib.Concepts.CircuitExport.Instance := do
  let n ← j.getObjValAs? Nat "vertices"
  unless n ≥ 2 do throw "MaxCut requires at least two vertices"
  let edges ← (← j.getObjValAs? (List Json) "edges").mapM fun e => do
    let u ← e.getObjValAs? Nat "u"
    let v ← e.getObjValAs? Nat "v"
    unless u < n && v < n && u != v do throw "Expected distinct, in-range edge endpoints"
    return (⟨u,v,← rational (← e.getObjVal? "weight")⟩ : WeightedEdge)
  let layers ← (← j.getObjValAs? (List Json) "layers").mapM fun l => do
    return (⟨← rational (← l.getObjVal? "gamma"),← rational (← l.getObjVal? "beta")⟩ : QAOALayer)
  unless !layers.isEmpty do throw "Expected at least one QAOA layer"
  (weightedMaxCut n edges layers).elaborate "maxcut-qaoa"

end OracqVerify.AlgorithmCircuits
