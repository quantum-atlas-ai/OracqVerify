module
public import OracqVerify.AlgorithmCircuits.Kernels

public section
namespace OracqVerify.AlgorithmCircuits
namespace Variational
open Kernel

/-- Static example angles indexed by layer and site; host training can substitute any rational table. -/
def angle (layer site : Nat) : Rat := piAngle * (1+((layer+1)*(site+2))%11:Nat)/17

def ansatz (n depth : Nat) : Word :=
  (List.range depth).flatMap fun l =>
    ((List.range n).map fun i => Gate.ry (angle l i) i) ++
    ((chain n).map fun (a,b) => cnot a b)

structure WeightedEdge where
  left : Nat
  right : Nat
  weight : Rat

structure QAOALayer where
  gamma : Rat
  beta : Rat

/-- Weighted MaxCut up to a common phase. Each layer has independent cost and mixer angles. -/
def weightedMaxCut (n : Nat) (edges : List WeightedEdge) (schedule : List QAOALayer) : Design :=
  let layers := schedule.flatMap fun l =>
    (edges.flatMap fun e => pairRotation .z e.left e.right (-e.weight*l.gamma)) ++
    (List.range n).flatMap (rx (2*l.beta))
  register n ((List.range n).map Gate.h ++ layers)

def maxcut (n k : Nat) : Design :=
  weightedMaxCut n ((chain n).map fun (a,b) => ⟨a,b,1⟩)
    ((List.range k).map fun l => ⟨angle l 1, angle l 2⟩)

def independentSet (n k : Nat) : Design :=
  let bits := List.range n
  register n ((List.range k).flatMap fun l =>
    (bits.map fun i => Gate.phase (angle l 0) i) ++ bits.flatMap fun i =>
      let neighbours := bits.filter fun j => i+1 == j || j+1 == i
      guard neighbours 0 (rx (angle l 1) i))

def bisection (n k : Nat) : Design :=
  let layers := (List.range k).flatMap fun l =>
    ((chain n).flatMap fun (i,j) => pairRotation .z i j (angle l 1)) ++
      ((chain n).flatMap fun (i,j) => pairRotation .x i j (angle l 2) ++
        pairRotation .y i j (angle l 2))
  register n ((List.range (n/2)).map Gate.x ++ layers)

def vqe (n k : Nat) : Design :=
  -- The hardware-efficient trial is read in one commuting Hamiltonian measurement group.
  let readX := if k%2 == 0 then (List.range n).map Gate.h else []
  register n (ansatz n ((k+1)/2) ++ readX)

def unitaryCoupledCluster (n k : Nat) : Design :=
  let count := 2*n
  let occupied := List.range n
  let virtuals := spanBits n n
  let singles := occupied.flatMap fun i => virtuals.flatMap fun j =>
    -- Parity of intervening orbitals controls the Jordan-Wigner sign.
    let parity := (spanBits (i+1) (j-i-1)).map fun m => Gate.ctrl [m] 1 [.z i]
    parity ++ givens i j (angle k (i+j)) ++ [.adj parity]
  register count (occupied.map Gate.x ++ singles)

def quantumKernel (n k : Nat) : Design :=
  let feature := fun (sample : Nat) =>
    ((List.range n).map Gate.h) ++ ((List.range n).map fun i => Gate.phase (angle sample i) i) ++
    ((chain n).flatMap fun (i,j) => pairRotation .z i j (angle sample i * angle sample j))
  register n (feature k ++ [.adj (feature (k+1))])

def classifier (n k : Nat) : Design :=
  let layers := (List.range k).flatMap fun l =>
    ((List.range n).flatMap fun i => rz (angle k i) i ++ [.ry (angle l i) i]) ++
      ((chain n).map fun (a,b) => Gate.ctrl [a] 1 [.z b])
  register n layers

def convolution (n k : Nat) : Design := Id.run do
  let mut active := List.range n
  let mut layers : Word := []
  for l in [:n.log2+1] do
    if active.length ≤ 1 then break
    for j in [:active.length/2] do
      let a := active[2*j]!
      let b := active[2*j+1]!
      layers := layers ++ pairRotation .x a b (angle k l) ++ [.ry (angle l j) b,
        .ctrl [b] 1 [.ry (angle (k+l) j) a]]
    active := active.zipIdx.filterMap fun (i,j) => if j%2==0 then some i else none
  return ⟨[("label",1),("features",n-1)],layers,[],some "label"⟩

def autoencoder (n k : Nat) : Design :=
  let trash := spanBits (n/2) (n-n/2)
  -- Reading zero on all discarded wires measures fidelity to the reference trash state.
  ⟨[("latent",n/2),("trash",trash.length)],ansatz n k,[],some "trash"⟩

def bornMachine (n k : Nat) : Design :=
  let body := (List.range k).flatMap fun l =>
    ((List.range n).map fun i => Gate.ry (angle l i) i) ++
    ((chain n).flatMap fun (i,j) => pairRotation .x i j (angle (l+1) i))
  register n body

def naturalGradient (n k : Nat) : Design :=
  -- Metric element of two Pauli generators in the trial state, from a Hadamard probe of PQ.
  let probe := n
  ⟨[("state",n),("overlap",1)], ansatz n k ++ [.h probe,
    .ctrl [probe] 1 [.x 0, .z (n-1)], .h probe],[],some "overlap"⟩

def parameterShift (n k : Nat) : Design :=
  -- Prepare both shifted samples coherently; conditional Z means give the +/- shift rule.
  let flag := n
  ⟨[("shifted_sample",n+1)], [.h flag,.ry (angle k 0 - piAngle/2) 0,
    .ctrl [flag] 1 [.ry piAngle 0]] ++ ansatz n k, [], some "shifted_sample"⟩

end Variational
open Variational in
def variational : List Algorithm := [
  ⟨"maxcut-qaoa","Alternate path MaxCut phase separation and transverse mixers for k layers.",maxcut⟩,
  ⟨"independent-set-alternating-operator","Controlled mixers stay in the path-independent-set subspace.",independentSet⟩,
  ⟨"balanced-bisection-xy-qaoa","Optimize a path cut with a particle-number conserving XY mixer.",bisection⟩,
  ⟨"variational-eigensolver-shot","For depth d, settings k=2d-1 and 2d measure ZZ bonds and X fields of the same trial state.",vqe⟩,
  ⟨"unitary-coupled-cluster-singles","Trotterized parity-corrected orbital excitations from a Hartree-Fock determinant.",unitaryCoupledCluster⟩,
  ⟨"quantum-kernel-estimation","Zero-frequency of a compute/uncompute ZZ feature map estimates a squared kernel.",quantumKernel⟩,
  ⟨"data-reuploading-classifier","Encode a feature vector between variational layers and read a Z label on bit zero.",classifier⟩,
  ⟨"quantum-convolutional-network","Reduce an input through convolution and deferred conditional pooling until a single label remains.",convolution⟩,
  ⟨"quantum-autoencoder","Encode supplied examples and estimate compression loss by all-zero trash fidelity.",autoencoder⟩,
  ⟨"quantum-circuit-born-machine","Sample the joint distribution of a k-layer entangling Born model.",bornMachine⟩,
  ⟨"quantum-geometric-tensor-shot","Estimate Re <X_0 Z_last> for the generator covariance metric; subtract one-point means on host.",naturalGradient⟩,
  ⟨"parameter-shift-gradient","Sample a coherent pair of shifted circuits; half the conditional expectation difference gives the gradient.",parameterShift⟩]
end OracqVerify.AlgorithmCircuits
