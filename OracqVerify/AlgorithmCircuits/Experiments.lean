module
public import OracqVerify.AlgorithmCircuits.Kernels

public section
namespace OracqVerify.AlgorithmCircuits
namespace Experiments
open Kernel

def basis (value wire : Nat) : Word := changeBasis ([Axis.x,.y,.z][value%3]!) wire

def shadows (n seed : Nat) : Design :=
  register n ((draws seed n).zipIdx.flatMap fun (v,i) => basis v i)

def processTomography (n setting : Nat) : Design :=
  let epr := (List.range n).flatMap fun i => [Gate.h i, cnot i (n+i)]
  let measureBasis := (List.range (2*n)).flatMap fun i => basis ((setting-1)/3^i) i
  ⟨[("choi_outcomes",2*n)],epr ++ [.call 0 (spanBits n n)] ++ measureBasis,
    [externalUnitary "process" n],some "choi_outcomes"⟩

def bellDifference (n _ : Nat) : Word :=
  (List.range n).flatMap fun i => [cnot i (i+n), .h i]

def bellSampling (n k : Nat) : Design :=
  let pair := bellDifference n k
  let second := (List.range n).flatMap fun i => [cnot (2*n+i) (3*n+i), .h (2*n+i)]
  let xorOut := (List.range (2*n)).map fun i => cnot (2*n+i) i
  -- Prepare four identical copies using the caller's preparation, repeated k times per copy.
  let copies := (List.range 4).map fun i => Gate.loop k [.call 0 (spanBits (i*n) n)]
  ⟨[("difference",2*n),("second_pair",2*n)],copies ++ pair ++ second ++ xorOut,
    [externalUnitary "prepare_copy" n],some "difference"⟩

def virtualDistillation (n k : Nat) : Design :=
  let copies := k+1
  let anc := n*copies
  let cyclicPerm := (List.range k).flatMap fun c =>
    (List.range n).flatMap fun i => exchangeBits (n*c+i) (n*(c+1)+i)
  ⟨[("copies",n*copies),("probe",1)],[.h anc,.ctrl [anc] 1 (.z 0 :: cyclicPerm),.h anc],
    [],some "probe"⟩

def echoDecay (n k : Nat) : Design :=
  -- Hahn echoes refocus quasistatic Z detuning; caller supplies the same free evolution twice.
  let bits := List.range n
  registerWithSlot bits
where
  registerWithSlot (bits : List Nat) : Design :=
    ⟨[("spin",n)],bits.map Gate.h ++ [.loop k ([.call 0 bits] ++ bits.map Gate.x ++ [.call 0 bits])] ++
      bits.map Gate.h, [externalUnitary "free_evolution" n],some "spin"⟩

def benchmarking (n k : Nat) : Design :=
  let rand := (draws (17+n) (n*k)).zipIdx.flatMap fun (v,j) =>
    let q := j%n
    match v%3 with
    | 0 => [Gate.h q]
    | 1 => [.phase (piAngle/2) q]
    | _ => [cnot q ((q+1)%n)]
  register n (rand ++ [.adj rand])

def crossEntropy (n k : Nat) : Design :=
  let cycles := (List.range k).flatMap fun l =>
    ((draws (n+l) n).zipIdx.flatMap fun (v,i) => match v%3 with
      | 0 => rx (piAngle/2) i
      | 1 => [Gate.ry (piAngle/2) i]
      | _ => [Gate.h i,.phase (piAngle/4) i]) ++
    ((chain n).filterMap fun (a,b) =>
      if a%2 == l%2 then some (Gate.ctrl [a] 1 [.z b]) else none)
  register n cycles

def iqp (n seed : Nat) : Design :=
  let bits := List.range n
  let phases := ((draws seed n).zipIdx.map fun (v,i) => Gate.phase ((v%8:Nat)*piAngle/4) i) ++
    ((chain n).map fun (i,j) => Gate.ctrl [i] 1 [.phase (piAngle/4) j]) ++
    ((List.range (n-2)).map fun i => Gate.ctrl [i,i+1] 3 [.z (i+2)])
  register n (bits.map Gate.h ++ phases ++ bits.map Gate.h)

def interferometry (n k : Nat) : Design :=
  let prepare := Gate.h 0 :: (spanBits 1 (n-1)).map (cnot 0)
  register n (prepare ++ [.loop k ((List.range n).map (Gate.phase (piAngle/(2*n+1:Nat))))] ++
    [.adj prepare])

end Experiments
open Experiments in
def experiments : List Algorithm := [
  ⟨"local-pauli-shadows","One local Pauli measurement setting on supplied input; PRNG seed k fixes all bases.",shadows⟩,
  ⟨"choi-process-tomography","Measure the Choi state of a supplied unitary process in base-three Pauli setting k-1.",processTomography⟩,
  ⟨"bell-difference-sampling","Bell-measure two independent pairs of identical pure states, then return their XOR.",bellSampling⟩,
  ⟨"virtual-distillation","Measure Re Tr(Z_0 rho^(k+1)) on supplied identical copies by cyclic interference.",virtualDistillation⟩,
  ⟨"hahn-spin-echo","Sample collective Hahn echo survival after k refocusing cycles.",echoDecay⟩,
  ⟨"randomized-mirror-benchmark","Execute a reproducible length-nk Clifford generator word and its inverse; measure survival.",benchmarking⟩,
  ⟨"cross-entropy-benchmark","Sample a random brickwork circuit for comparison with its ideal output probabilities.",crossEntropy⟩,
  ⟨"iqp-sampling","Sample a commuting diagonal degree-three phase polynomial between Hadamard layers.",iqp⟩,
  ⟨"ghz-phase-interferometry","Measure a collective phase after k sensing periods with GHZ preparation and decoding.",interferometry⟩]
end OracqVerify.AlgorithmCircuits
