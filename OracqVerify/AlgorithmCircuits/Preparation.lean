module
public import OracqVerify.AlgorithmCircuits.Kernels

public section
namespace OracqVerify.AlgorithmCircuits
namespace Preparation
open Kernel

def catState (n k : Nat) : Design :=
  register n ([.h 0, .phase (piAngle/(k:Rat)) 0] ++ (spanBits 1 (n-1)).map (cnot 0))

def dicke (n k : Nat) : Design :=
  let weight := 1 + (k-1)%n
  register n ((List.range n).flatMap fun i => (List.range (2^i)).flatMap fun pattern =>
    let used := popcount pattern i
    let left := weight-used
    if left == 0 || used > weight || left > n-i then [] else
      guard (List.range i) pattern [.ry (probAngle left (n-i)) i])

/-- Integral of the affine density f(x)=x+k over integer bins of unit width, scaled by two. -/
def intervalMass (k start count : Nat) : Nat := count*(2*start+count+2*k)

def integrable (n k : Nat) : Design :=
  let bits := List.range n
  register n (bits.reverse.flatMap fun i => (List.range (2^(n-i-1))).flatMap fun hi =>
    let start := hi * 2^(i+1)
    let half := 2^i
    guard (bits.drop (i+1)) hi [.ry (probAngle (intervalMass k (start+half) half)
      (intervalMass k start (2*half))) i])

/-- A coherent q-sample from a binary Bayesian network with two parents per interior node. -/
def bayesian (n k : Nat) : Design :=
  register n ((List.range n).flatMap fun i =>
    let count := min 2 i
    let parents := spanBits (i-count) count
    (List.range (2^count)).flatMap fun v =>
      guard parents v [.ry (probAngle (1+(k+i+v*v) % 7) 8) i])

def slater (n k : Nat) : Design :=
  let occupied := (List.range ((n+1)/2)).map Gate.x
  let rotations := (List.range k).flatMap fun layer => (chain n).flatMap fun (i,j) =>
    if i%2 == layer%2 then givens i j (piAngle/(i+layer+2:Nat)) else []
  register n (occupied ++ rotations)

def graphState (n k : Nat) : Design :=
  let edges := (List.range n).flatMap fun j => ((List.range j).filterMap fun i =>
    if j == i+1 || k.testBit (j-i-1) then some (Gate.ctrl [i] 1 [.z j]) else none)
  register n ((List.range n).map Gate.h ++ edges)

def thermofield (n k : Nat) : Design :=
  let excitations := (List.range n).map fun i =>
    Gate.ry (probAngle 1 (1+(k+1)*(i+1))) i
  ⟨[("system",n),("purifier",n)], excitations ++ (List.range n).map (fun i => cnot i (n+i)),
    [], some "system"⟩

def coherentGibbs (n k : Nat) : Design :=
  let wall := probAngle 1 (k+2)
  register n (.h 0 :: (chain n).flatMap fun (i,j) =>
    [.ry wall j, cnot i j])

/-- Direct binary angle transduction preserves the address. Postselect the flag for sine amplitudes. -/
def transduction (n k : Nat) : Design :=
  ⟨[("address",n),("success",1)], (List.range n).map Gate.h ++ (List.range n).map
    (fun i => Gate.ctrl [i] 1 [.ry (piAngle*(2^i:Nat)/((2^n:Nat)*k)) n]), [], some "success"⟩

/-- Domain-wall unary encoding by conditional stick breaking with uniform or tilted weights. -/
def unaryLoader (n k : Nat) : Design :=
  let mass := fun i => (n-i)*(2*k+i+n-1)/2
  let splits := (chain n).flatMap fun (i,j) =>
    -- The single particle at i can stay or move on; negative angle gives positive transfer.
    givens i j (-(probAngle (mass (i+1)) (mass i)))
  register n (.x 0 :: splits)

def qrom (n k : Nat) : Design :=
  let address := List.range n
  let dataBits := spanBits n n
  let load := (List.range (2^n)).flatMap fun a =>
    let out := xmask dataBits (a*a+k)
    if out.isEmpty then [] else guard address a out
  ⟨[("address",n),("word",n)],load,[],some "word"⟩

/-- Prepare a coherent encoding of stationary paths of a binary Markov chain, including emissions. -/
def hiddenMarkov (n k : Nat) : Design :=
  let path := .h 0 :: (chain n).flatMap (fun (i,j) =>
    [.ry (probAngle 1 (k+2)) j, cnot i j])
  let emissions := (List.range n).flatMap fun i =>
    [.ry (probAngle 1 (k+3)) (n+i), cnot i (n+i)]
  ⟨[("hidden",n),("emissions",n)],path ++ emissions,[],some "emissions"⟩

end Preparation
open Preparation in
def preparation : List Algorithm := [
  ⟨"cat-state-preparation","Coherent GHZ fanout with relative phase pi/k.",catState⟩,
  ⟨"dicke-state-preparation","Prepare the uniform superposition of strings of weight 1+(k-1) mod n.",dicke⟩,
  ⟨"grover-rudolph-loading","Load a linearly increasing density x+k using exact dyadic interval masses.",integrable⟩,
  ⟨"bayesian-network-qsample","Coherently sample a two-parent Bayesian network with k-selected conditionals.",bayesian⟩,
  ⟨"slater-determinant-preparation","Apply k layers of orbital Givens rotations to an occupied Fock reference.",slater⟩,
  ⟨"graph-state-preparation","Prepare a path graph state with k-selected distance chords.",graphState⟩,
  ⟨"thermofield-double","Purify independent thermal modes with odds 1/((k+1)(i+1)).",thermofield⟩,
  ⟨"coherent-ising-gibbs","Prepare the square-root Gibbs law of an open Ising chain, wall probability 1/(k+2).",coherentGibbs⟩,
  ⟨"amplitude-transduction","Encode sin(pi*x/(2*k*2^n)) in amplitudes conditional on the success flag.",transduction⟩,
  ⟨"unary-amplitude-loading","Prepare a single excitation with probabilities proportional to k+i.",unaryLoader⟩,
  ⟨"quantum-read-only-memory","Coherently XOR the fixed n-bit lookup table f(a)=a^2+k into the word.",qrom⟩,
  ⟨"hidden-markov-sampling","Coherently generate n hidden states and noisy observed emissions.",hiddenMarkov⟩]
end OracqVerify.AlgorithmCircuits
