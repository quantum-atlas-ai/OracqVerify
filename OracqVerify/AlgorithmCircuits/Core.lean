module

public import Qatlib.Concepts.CircuitExport.Json

/-! Construction and checked elaboration of static algorithm families into public Qatlib circuits. -/

@[expose] public section

namespace OracqVerify.AlgorithmCircuits

open Qatlib.Concepts.CircuitExport

inductive Gate where
  | h (i : Nat)
  | x (i : Nat)
  | z (i : Nat)
  | ry (angle : Rat) (i : Nat)
  | phase (angle : Rat) (i : Nat)
  | gphase (angle : Rat)
  | ctrl (bits : List Nat) (value : Nat) (body : List Gate)
  | adj (body : List Gate)
  | loop (count : Nat) (body : List Gate)
  | call (slot : Nat) (wires : List Nat)
  deriving Inhabited

abbrev Word := List Gate

structure Design where
  ports : List (String × Nat)
  body : Word
  slots : List Slot := []
  readout : Option String := none

structure Algorithm where
  id : String
  summary : String
  build : Nat → Nat → Design

/-- Rational radians used before rounding to the common twelve-decimal interchange precision. -/
def piAngle : Rat := 3141592653590 / 1000000000000

def quantize (a : Rat) : Rat := ((a * 1000000000000 + 1/2).floor : Rat) / 1000000000000

/-- Convert a bounded nonnegative preparation angle computed by the host to rational radians. -/
def positiveAngle (x : Float) : Rat :=
  ((x * 1.0e12 + 0.5).floor.toUInt64.toNat : Rat) / 1000000000000

def cnot (a b : Nat) : Gate := .ctrl [a] 1 [.x b]

def exchangeBits (a b : Nat) : Word := [cnot a b, cnot b a, cnot a b]

def rx (angle : Rat) (i : Nat) : Word :=
  [.h i, .phase angle i, .h i, .gphase (-angle/2)]

def rz (angle : Rat) (i : Nat) : Word := [.phase angle i, .gphase (-angle/2)]

def spanBits (base size : Nat) : List Nat := (List.range size).map (base + ·)

/-- Pair adjacent instructions on each pass so long straight-line words have logarithmic source depth. -/
def balanced {slots : List Slot} {width : Nat} (word : Array (Circuit slots width)) :
    Circuit slots width := Id.run do
  if word.isEmpty then return .id
  let mut level := word
  for _ in [:word.size.log2 + 1] do
    if level.size == 1 then break
    let mut next := #[]
    for i in [:(level.size + 1) / 2] do
      let first := level[2*i]?.getD .id
      next := next.push (match level[2*i + 1]? with
        | none => first
        | some second => .seq first second)
    level := next
  return level[0]?.getD .id

def oneWire (n i : Nat) : Except String (View n 1) :=
  if h : i < n then .ok (.single ⟨i,h⟩) else .error s!"Wire {i} is outside width {n}"

def viewOf (n width : Nat) (wires : List Nat) : Except String (View n width) := do
  if len : wires.length = width then
    let index (i : Fin width) : Nat := wires[i.cast len.symm]
    if fits : ∀ i, index i < n then
      if unique : ∀ i j, index i = index j → i = j then
        return ⟨fun i => ⟨index i, fits i⟩, fun {i j} h => unique i j (congrArg Fin.val h)⟩
      else throw "Repeated wire in a register view"
    else throw "Wire outside the public layout"
  else throw s!"Expected {width} wires, received {wires.length}"

def elaborateGate (slots : List Slot) (n : Nat) (g : Gate) :
    Except String (Circuit slots n) := do
  match g with
  | .h i => return .h (← oneWire n i)
  | .x i => return .x (← oneWire n i)
  | .z i => return .z (← oneWire n i)
  | .ry a i => return .ry (quantize a) (← oneWire n i)
  | .phase a i => return .phase (quantize a) (← oneWire n i)
  | .gphase a => return .gphase (quantize a)
  | .ctrl bits value body =>
    if count : value < 2 ^ bits.length then
      return .control (← viewOf n bits.length bits) ⟨value,count⟩ (balanced (← body.attach.mapM (fun v => elaborateGate slots n v.val)).toArray)
    else throw "Control pattern exceeds its register"
  | .adj body => return .adjoint (balanced (← body.attach.mapM (fun v => elaborateGate slots n v.val)).toArray)
  | .loop count body =>
    unless count < 2^63 do throw "Repeat count exceeds the RIR limit"
    return .repeat count (balanced (← body.attach.mapM (fun v => elaborateGate slots n v.val)).toArray)
  | .call idx wires =>
    if bound : idx < slots.length then
      let s : Fin slots.length := ⟨idx,bound⟩
      return .call s (← viewOf n slots[s].width wires)
    else throw s!"Unknown external slot index {idx}"
termination_by sizeOf g
decreasing_by
  all_goals
    have h := List.sizeOf_lt_of_mem v.property
    simp_wf
    omega

/-- Register order, control-wire protection and slot capabilities are checked for each instance. -/
def Design.elaborate (d : Design) (id : String) : Except String Instance := do
  let ports := d.ports.map fun (name,width) => (⟨name,width⟩ : Port)
  unless !ports.isEmpty && ports.all (·.width > 0) && (ports.map Port.name).Nodup do
    throw "Invalid public port layout"
  let entry := id.replace "-" "_"
  unless (entry :: d.slots.map Slot.name).Nodup do throw "Repeated module name"
  if let some readout := d.readout then
    unless (ports.map Port.name).contains readout do throw "Unknown terminal readout"
  let gates ← d.body.mapM (elaborateGate d.slots (ports.map Port.width).sum)
  let circuit := balanced gates.toArray
  unless circuit.wellFormed do throw "Protected control wire or slot capability violation"
  return ⟨entry,ports,d.slots,circuit,d.readout⟩

def Algorithm.instantiate (algorithm : Algorithm) (n k : Nat) : Except String Instance := do
  unless n ≥ 2 && k ≥ 1 do throw "Parameters require n >= 2 and k >= 1"
  (algorithm.build n k).elaborate algorithm.id

end OracqVerify.AlgorithmCircuits
