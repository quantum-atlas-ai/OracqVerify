module
public import OracqVerify.AlgorithmCircuits.Kernels

public section
namespace OracqVerify.AlgorithmCircuits
namespace Spectral
open Kernel

def gradient (n k : Nat) : Design :=
  let x := List.range n
  let y := spanBits n n
  let phaseRamp := fun (bits : List Nat) (slope : Nat) =>
    bits.zipIdx.map fun (i,j) => Gate.phase (2*piAngle*((slope*2^j)%(2^n):Nat)/(2^n:Nat)) i
  ⟨[("gradient",2*n)],(x++y).map Gate.h ++ phaseRamp x k ++
    phaseRamp y (2*k+1) ++ [.adj (qft x),.adj (qft y)],[],some "gradient"⟩

def linearSolve (n k : Nat) : Design :=
  let bits := spanBits n (k+1)
  let system := List.range n
  let flag := n+k+1
  let pe := bits.map Gate.h ++ (bits.zipIdx.map fun (i,j) =>
    Gate.ctrl [i] 1 [.loop (2^j) [.call 0 system]]) ++ [.adj (qft bits)]
  let inverse := (spanBits 1 (2^(k+1)-1)).map fun j =>
    Gate.ctrl bits j [.ry (probAngle 1 (j*j)) flag]
  ⟨[("rhs",n),("phase",k+1),("success",1)], pe ++ inverse ++ [.adj pe],
    [externalUnitary "positive_grid_evolution" n], some "success"⟩

def signalProcessing (n k : Nat) : Design :=
  let signal := rx (piAngle/n) 0
  let phases := (List.range k).flatMap fun j => signal ++ rz (piAngle/(j+2:Nat)) 0
  register 1 (rz (piAngle/4) 0 ++ phases)

def signalPhase (i : Nat) (a : Rat) : Word := [.gphase a,.phase (-2*a) i]

def singularTransform (n k : Nat) : Design :=
  let op : Word := [.call 0 (List.range (n+1))]
  let sequence := (List.range k).flatMap fun j =>
    (if j%2 == 0 then op else [.adj op]) ++ signalPhase n (piAngle/(j+2:Nat))
  ⟨[("system",n),("signal",1)],signalPhase n (piAngle/4) ++ sequence,
    [⟨"block", [⟨"system",n⟩,⟨"signal",1⟩],.blockEncoding 1,true,true⟩],some "signal"⟩

def lcu (n k : Nat) : Design :=
  let flag := n
  let prep : Word := [.ry (probAngle 1 (k+1)) flag]
  let select : Word := [.ctrl [flag] 0 [.call 0 (List.range n)],
    .ctrl [flag] 1 [.call 1 (List.range n)]]
  ⟨[("system",n),("signal",1)],prep ++ select ++ [.adj prep],
    [externalUnitary "left_unitary" n, externalUnitary "right_unitary" n],some "signal"⟩

def qubitization (n k : Nat) : Design :=
  let flag := n
  let prep : Word := [.h flag]
  -- SELECT between two Hermitian involutions X_0 and the full Z string.
  let block := prep ++ [.ctrl [flag] 0 [.x 0],.ctrl [flag] 1 ((List.range n).map Gate.z)] ++ [.adj prep]
  ⟨[("system",n),("signal",1)],[.loop k (block ++ [.z flag])],[],some "signal"⟩

def rodeo (n k : Nat) : Design :=
  let rounds := (List.range k).flatMap fun j =>
    let anc := n+j
    let t := 1+(j*7)%11
    [Gate.h anc, .ctrl [anc] 1 [.loop t [.call 0 (List.range n)]],
      .phase (-piAngle*t/4) anc,.h anc]
  ⟨[("system",n),("flags",k)],rounds,[externalUnitary "time_step" n],some "flags"⟩

def circulant (n k : Nat) : Design :=
  let prep : Word := [.ry (probAngle k (k+1)) n]
  ⟨[("position",n),("signal",1)],prep ++ [.ctrl [n] 1 (increment (List.range n))] ++ [.adj prep],
    [],some "signal"⟩

/-- Two-term truncated Taylor LCU for exp(-i H t), H a Hermitian involution, t=1/k. -/
def taylor (n k : Nat) : Design :=
  -- Degree two: (1 - t^2/2) I - i t H with nonnegative coefficient magnitudes.
  let prep : Word := [.ry (probAngle (2*k) (2*k*k-1+2*k)) n]
  ⟨[("system",n),("success",1)],prep ++ [.ctrl [n] 1 [.gphase (-piAngle/2),
    .call 0 (List.range n)]] ++ [.adj prep],
    [externalUnitary "hamiltonian_involution" n],some "success"⟩

end Spectral
open Spectral in
def spectral : List Algorithm := [
  ⟨"jordan-gradient-estimation","Estimate both components of an affine phase-oracle gradient on two n-bit grids.",gradient⟩,
  ⟨"hhl-grid-linear-solver","Solve a positive grid-spectrum system on supplied RHS with k+1 phase bits and heralded reciprocal rotation.",linearSolve⟩,
  ⟨"quantum-signal-processing","Single-qubit degree-k signal transformation at signal rotation pi/n.",signalProcessing⟩,
  ⟨"singular-value-transformation","Alternating block and adjoint with k projector phases for a square zero-signal block.",singularTransform⟩,
  ⟨"linear-combination-of-unitaries","Herald (k U + V)/(k+1) with a single PREPARE/SELECT/UNPREPARE selector.",lcu⟩,
  ⟨"hamiltonian-qubitization","Iterate the signal reflection and two-involution projected-unitary walk k times.",qubitization⟩,
  ⟨"rodeo-eigenstate-filter","Postselect all flags zero for a product of k finite-time eigenphase filters centered at pi/4.",rodeo⟩,
  ⟨"circulant-block-encoding","Herald a normalized two-tap convolution (I+k S)/(1+k) with cyclic shift S.",circulant⟩,
  ⟨"truncated-taylor-simulation","Degree-two evolution for an involution at time 1/k, heralded with LCU normalization.",taylor⟩]
end OracqVerify.AlgorithmCircuits
