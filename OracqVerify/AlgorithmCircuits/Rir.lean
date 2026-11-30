module

public import OracqVerify.AlgorithmCircuits.Core
public import OracqVerify.RIR.Syntax

/-! Emit Oracq RIR from the same elaborated Qatlib term that is serialized by the source exporter. -/

public section

namespace OracqVerify.AlgorithmCircuits

open Lean Qatlib.Concepts.CircuitExport

private def registers (ports : List Port) : List RIR.Register :=
  ports.map fun p => ⟨p.name, ⟨.bits,p.width⟩⟩

private def decimal (angle : Rat) : Except String JsonNumber := do
  let scaled := angle * 1000000000000
  unless scaled.den == 1 do throw "Angle exceeds the interchange precision"
  let mut m := scaled.num
  let mut exponent := 12
  for _ in [:12] do
    if m % 10 != 0 then break
    m := m / 10
    exponent := exponent - 1
  return ⟨m,exponent⟩

private def slotModule (slot : Slot) : Except String RIR.Module := do
  let attrs ← match slot.contract with
    | .xorOracle => pure [("oracle_paradigm", Json.str "database_xor")]
    | .phaseOracle => pure [("oracle_paradigm", Json.str "phase_oracle")]
    | .unitary => pure [("oracle_paradigm", Json.str "unitary")]
    | .blockEncoding a => pure [("oracle_paradigm", Json.str "block_encoding"),
        ("be_alpha", Json.num (← decimal a))]
  return ⟨slot.name, registers slot.ports, [], none, attrs ++ [
    ("implementation_status",.str "unresolved"), ("supports_controlled",.bool slot.controlled),
    ("supports_adjoint",.bool slot.adjoint)], []⟩

private def operand (frame : Array RIR.Span) (bits : List Nat) : Except String RIR.Ref := do
  let spans ← bits.mapM fun bit => frame[bit]?.elim (.error "Invalid wire") Except.ok
  let merged := spans.foldl (fun acc s => match acc with
    | prev :: rest =>
      if prev.register == s.register && prev.start + prev.width == s.start then
        {prev with width := prev.width + s.width} :: rest else s :: acc
    | [] => [s]) ([] : List RIR.Span)
  return ⟨⟨.bits,bits.length⟩, merged.reverse⟩

private def arguments (frame : Array RIR.Span) (ports : List Port) (bits : List Nat) :
    Except String (List RIR.Ref) := do
  match ports with
  | [] => return []
  | p :: ps => return (← operand frame (bits.take p.width)) :: (← arguments frame ps (bits.drop p.width))

private def instructions {slots : List Slot} {n : Nat} (frame : Array RIR.Span) :
    Circuit slots n → Except String (List RIR.Instruction)
  | .id => pure []
  | .seq a b => do return (← instructions frame a) ++ (← instructions frame b)
  | .h v => do return [.unary .h (← operand frame v.wires)]
  | .x v => do return [.unary .x (← operand frame v.wires)]
  | .z v => do return [.unary .z (← operand frame v.wires)]
  | .ry a v => do return [.unary (.ry (← decimal a)) (← operand frame v.wires)]
  | .phase a v => do return [.phase (← decimal a) (← operand frame v.wires)]
  | .gphase a => do return [.gphase (← decimal a)]
  | .call i v => do return [.call slots[i].name (← arguments frame slots[i].ports v.wires) []]
  | .control v pattern body => do return [.control (← operand frame v.wires) pattern.val (← instructions frame body)]
  | .adjoint body => do return [.adjoint (← instructions frame body)]
  | .repeat k body => do return [.repeat k (← instructions frame body)]

def toRIR (term : Instance) : Except String RIR.Program := do
  let frame := (term.ports.flatMap fun p =>
    (List.range p.width).map fun i => (⟨p.name,i,1⟩ : RIR.Span)).toArray
  let attrs := term.readout.toList.map fun r => ("readout_register", Json.str r)
  let entry : RIR.Module := ⟨term.entry, registers term.ports, [], some (← instructions frame term.circuit), attrs, []⟩
  return ⟨term.entry, (← term.slots.mapM slotModule) ++ [entry]⟩

end OracqVerify.AlgorithmCircuits
