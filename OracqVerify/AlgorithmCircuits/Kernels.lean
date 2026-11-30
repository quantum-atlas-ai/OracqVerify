module
public import OracqVerify.AlgorithmCircuits.Core

public section
namespace OracqVerify.AlgorithmCircuits
namespace Kernel

def register (n : Nat) (body : Word) : Design :=
  ⟨[("data", n)], body, [], some "data"⟩

def xmask (bits : List Nat) (v : Nat) : Word :=
  bits.zipIdx.filterMap fun (i,j) => if v.testBit j then some (.x i) else none

def guard (bits : List Nat) (v : Nat) (w : Word) : Word :=
  if bits.isEmpty then w else [.ctrl bits v w]

def qft (bits : List Nat) : Word := Id.run do
  let mut w := []
  for (hi,j) in bits.zipIdx.reverse do
    w := w ++ [.h hi]
    for (lo,i) in (bits.take j).zipIdx do
      w := w ++ [.ctrl [lo] 1 [.phase (piAngle / (2^(j-i) : Nat)) hi]]
  for i in [:bits.length / 2] do
    w := w ++ exchangeBits bits[i]! bits[bits.length-1-i]!
  return w

/-- Add one modulo 2^width, targeting high bits before changing their controls. -/
def increment (bits : List Nat) : Word :=
  bits.zipIdx.reverse.flatMap fun (b,i) => guard (bits.take i) (2^i-1) [.x b]

inductive Axis where | x | y | z deriving Inhabited, DecidableEq

def changeBasis (p : Axis) (b : Nat) : Word :=
  match p with
  | .x => [.h b]
  | .y => [.phase (-piAngle/2) b, .h b]
  | .z => []

/-- exp(-i theta P/2), including its phase on a coherently controlled branch. -/
def rotatePauli (ops : List (Axis × Nat)) (theta : Rat) : Word :=
  match ops.reverse with
  | [] => [.gphase (-theta/2)]
  | (_,target) :: rest =>
    let prep := (ops.flatMap fun (p,i) => changeBasis p i) ++ rest.map fun (_,i) => cnot i target
    prep ++ rz theta target ++ [.adj prep]

def chain (n : Nat) : List (Nat × Nat) := (List.range (n-1)).map fun i => (i,i+1)

def pairRotation (p : Axis) (i j : Nat) (angle : Rat) : Word :=
  rotatePauli [(p,i),(p,j)] angle

/-- Real rotation of |10>, |01>, leaving vacuum and double occupancy invariant. -/
def givens (i j : Nat) (angle : Rat) : Word :=
  [cnot i j, .ctrl [j] 1 [.ry angle i], cnot i j]

def probAngle (ones total : Nat) : Rat :=
  positiveAngle (2 * Float.asin (Float.sqrt (ones.toFloat / total.toFloat)))

def popcount (x width : Nat) : Nat := ((List.range width).filter x.testBit).length

def externalUnitary (name : String) (n : Nat) : Qatlib.Concepts.CircuitExport.Slot :=
  ⟨name, [⟨"data", n⟩], .unitary, true, true⟩

/-- Deterministic Park-Miller stream. A seed identifies a reproducible experimental setting. -/
def draws (seed count : Nat) : List Nat := Id.run do
  let mut state := seed % 2147483646 + 1
  let mut values := #[]
  for _ in [:count] do
    state := state * 48271 % 2147483647
    values := values.push state
  return values.toList

end Kernel
end OracqVerify.AlgorithmCircuits
