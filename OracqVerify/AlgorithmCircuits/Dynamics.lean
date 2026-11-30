module
public import OracqVerify.AlgorithmCircuits.Kernels

public section
namespace OracqVerify.AlgorithmCircuits
namespace Dynamics
open Kernel

def ising (n steps : Nat) : Design :=
  let dt := 1/(steps : Rat)
  let bonds := (chain n).flatMap fun (i,j) => pairRotation .z i j (2*dt)
  let field := (List.range n).flatMap (rx dt)
  register n [.loop steps (bonds ++ field)]

def heisenberg (n steps : Nat) : Design :=
  let half := (chain n).flatMap fun (i,j) =>
    [Axis.x,.y,.z].map fun p => pairRotation p i j (1/(steps:Rat))
  register n [.loop steps (half.flatten ++ half.reverse.flatten)]

/-- Spin orbitals alternate up/down along an open chain. The on-site phase is exp(-i U dt n_up n_down). -/
def hubbard (n steps : Nat) : Design :=
  let dt := 1/(steps:Rat)
  let kinetic := (List.range (2*n-2)).flatMap fun i => [Axis.x,.y].flatMap fun p =>
    rotatePauli [(p,i),(.z,i+1),(p,i+2)] (-dt)
  let potential := (List.range n).map fun i => Gate.ctrl [2*i] 1 [.phase (-2*dt) (2*i+1)]
  register (2*n) [.loop steps (kinetic ++ potential)]

/-- Diagonal quadratics are synthesized using x^2 = sum b_i 2^(2i) + 2 sum b_i b_j 2^(i+j). -/
def quadratic (n : Nat) (scale : Rat) (signed : Bool) : Word :=
  let weight := fun i => if signed && i+1 == n then -(2^(i):Rat) else (2^(i):Rat)
  (List.range n).flatMap fun j =>
    Gate.phase (scale * weight j ^ 2) j :: (List.range j).map fun i =>
      Gate.ctrl [i] 1 [.phase (2*scale*weight i*weight j) j]

def splitOperator (n steps : Nat) : Design :=
  let scale := -piAngle / ((2^n:Nat)*(steps:Rat))
  let ft := qft (List.range n)
  register n [.loop steps (quadratic n (scale/2) false ++ ft ++ quadratic n scale true ++
    [.adj ft] ++ quadratic n (scale/2) false)]

/-- Star and face stabilizers of an n by n square torus, one qubit per oriented edge. -/
def toricEvolution (n k : Nat) : Design :=
  let edge := fun x y d => 2*((x%n)+n*(y%n))+d
  let body := (List.range n).flatMap fun y => (List.range n).flatMap fun x =>
    let star := [edge x y 0,edge x y 1,edge (x+n-1) y 0,edge x (y+n-1) 1]
    let face := [edge x y 0,edge (x+1) y 1,edge x (y+1) 0,edge x y 1]
    rotatePauli (star.map (Axis.x,·)) (-(2/(k:Rat))) ++
      rotatePauli (face.map (Axis.z,·)) (-(2/(k:Rat)))
  register (2*n*n) body

def qdrift (n steps : Nat) : Design :=
  let count := 2*n-1
  let angle := 2*(count:Rat)/steps
  let sample := (draws (n+steps) steps).flatMap fun value =>
    let j := value % count
    if j < n then rx angle j else pairRotation .z (j-n) (j-n+1) angle
  register n sample

/-- Filter an Ising chain with a fresh success qubit per bond. All-zero flags realize the product. -/
def imaginaryTime (n k : Nat) : Design :=
  let rejectAngle := probAngle k (k+1)
  let body := (chain n).flatMap fun (i,j) =>
    [cnot i j,.ctrl [j] 1 [.ry rejectAngle (n+i)],cnot i j]
  ⟨[("spin",n),("flags",n-1)],(List.range n).map Gate.h ++ body,[],some "flags"⟩

/-- Collision model for exp(-i rho): interact with k fresh copies by exp(-i SWAP/k). -/
def densityExponentiation (n k : Nat) : Design :=
  let system := List.range n
  let collisions := (List.range k).flatMap fun i =>
    let partner := spanBits (n*(i+1)) n
    let flag := (k+1)*n
    let controlledSwap := Gate.ctrl [flag] 1 ((system.zip partner).flatMap fun (a,b) => exchangeBits a b)
    let estimate : Word := [.h flag, controlledSwap, .h flag]
    estimate ++ rz (2/(k:Rat)) flag ++ [.adj estimate]
  ⟨[("system",n),("copies",n*k),("parity",1)],collisions,[],some "system"⟩

def swapNetwork (n k : Nat) : Design :=
  let layers := (List.range n).flatMap fun layer => (chain n).flatMap fun (i,j) =>
    if i%2 != layer%2 then [] else
      givens i j (1/(k:Rat)) ++ [.ctrl [i] 1 [.phase (piAngle-1/(k:Rat)) j]] ++ exchangeBits i j
  register n layers

def kickedTop (n k : Nat) : Design :=
  let twist := (List.range n).flatMap fun j => (List.range j).flatMap fun i =>
    pairRotation .z i j (1/(n:Rat))
  register n [.loop k ((List.range n).map (Gate.ry (piAngle/2)) ++ twist)]

def anneal (n k : Nat) : Design :=
  let body := (List.range k).flatMap fun i =>
    let s : Rat := ((2*i+1):Nat)/(2*k:Nat)
    ((List.range n).flatMap (rx (-2*(1-s)/k))) ++
      ((chain n).flatMap fun (a,b) => pairRotation .z a b (-2*s/k)) ++ rz (s/k) 0
  register n ((List.range n).map Gate.h ++ body)

end Dynamics
open Dynamics in
def dynamics : List Algorithm := [
  ⟨"ising-product-formula","First-order real-time simulation of a transverse-field Ising chain for time one with k slices.",ising⟩,
  ⟨"heisenberg-strang","Symmetric second-order product formula for open XXX exchange, time one with k slices.",heisenberg⟩,
  ⟨"hubbard-jordan-wigner","Trotterize spinful nearest-neighbor hopping and on-site U=2 for k steps.",hubbard⟩,
  ⟨"split-operator-schrodinger","Strang split between position potential and signed Fourier kinetic energy.",splitOperator⟩,
  ⟨"toric-code-evolution","Exponentiate the commuting toric-code Hamiltonian at time 1/k on an n by n torus.",toricEvolution⟩,
  ⟨"qdrift","Draw k reproducible Pauli exponentials from the equal-weight Ising Hamiltonian.",qdrift⟩,
  ⟨"imaginary-time-filter","Herald an Ising Gibbs amplitude filter with one flag per bond, wall weight 1/sqrt(k+1).",imaginaryTime⟩,
  ⟨"density-matrix-exponentiation","Couple the system to k independent caller-supplied density copies by partial SWAP.",densityExponentiation⟩,
  ⟨"fermionic-swap-network","Route every orbital pair through a hopping/density interaction and a fermionic exchange.",swapNetwork⟩,
  ⟨"quantum-kicked-top","Apply k collective y rotations and all-to-all one-axis twisting kicks (global phase omitted).",kickedTop⟩,
  ⟨"digitized-quantum-annealing","Interpolate the X driver into a longitudinally pinned Ising objective over k slices.",anneal⟩]
end OracqVerify.AlgorithmCircuits
