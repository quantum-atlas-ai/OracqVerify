module

public import OracqVerify.AlgorithmCircuits.Kernels

/-! Static circuits for quantum oracle queries, search, and spectral estimation. -/

public section

namespace OracqVerify.AlgorithmCircuits

open Qatlib.Concepts.CircuitExport

namespace QueryGates

/-- Each slot has an ordered interface and can be used coherently or reversed. -/
def slot (name : String) (ports : List (String × Nat)) (contract : Contract := .unitary) : Slot :=
  ⟨name, ports.map fun (port, width) => ⟨port, width⟩, contract, true, true⟩

def hadamards (bits : List Nat) : Word := bits.map Gate.h

/-- Apply an exact minus sign to one little-endian basis label. -/
def basisSign (bits : List Nat) (value : Nat) : Word :=
  match bits with
  | [] => [.gphase piAngle]
  | first :: rest =>
    let flip := if value.testBit 0 then [] else [Gate.x first]
    let sign := if rest.isEmpty then Gate.z first else .ctrl rest (value / 2) [.z first]
    flip ++ [sign] ++ flip

/-- The reflection about the uniform state has the positive sign on that state. -/
def diffusion (bits : List Nat) : Word :=
  hadamards bits ++ basisSign bits 0 ++ hadamards bits ++ [.gphase piAngle]

/-- Positive-sign Fourier transform on wires listed from least to most significant. -/
abbrev qft := Kernel.qft

/-- Store all binary powers as static loops with separate coherent controls. -/
def powers (bits : List Nat) (iterate : Word) : Word :=
  bits.zipIdx |>.map fun (wire, bit) => .ctrl [wire] 1 [.loop (2 ^ bit) iterate]

def estimate (bits : List Nat) (iterate : Word) : Word :=
  hadamards bits ++ powers bits iterate ++ [.adj (qft bits)]

end QueryGates

open QueryGates

private def deutschJozsa (n _ : Nat) : Design :=
  let input := spanBits 0 n
  ⟨[("input", n)], hadamards input ++ [.call 0 input] ++ hadamards input,
    [slot "promise_phase" [("input", n)] .phaseOracle], some "input"⟩

private def bernsteinVazirani (n _ : Nat) : Design :=
  let input := spanBits 0 n
  ⟨[("input", n), ("answer", 1)],
    [.x n, .h n] ++ hadamards input ++ [.call 0 (input ++ [n])] ++ hadamards input ++ [.h n, .x n],
    [slot "linear_xor" [("input", n), ("answer", 1)] .xorOracle], some "input"⟩

private def simonSample (n _ : Nat) : Design :=
  let input := spanBits 0 n
  ⟨[("input", n), ("answer", n)],
    hadamards input ++ [.call 0 (spanBits 0 (2*n))] ++ hadamards input,
    [slot "periodic_xor" [("input", n), ("answer", n)] .xorOracle], some "input"⟩

private def groverSearch (n iterations : Nat) : Design :=
  let input := spanBits 0 n
  ⟨[("search", n)], hadamards input ++ [.loop iterations (.call 0 input :: diffusion input)],
    [slot "marked_phase" [("search", n)] .phaseOracle], some "search"⟩

private def fixedPointWord (start sourcePhase targetPhase : Word) : Nat → Word
  | 0 => start
  | count + 1 =>
    let previous := fixedPointWord start sourcePhase targetPhase count
    previous ++ targetPhase ++ [.adj previous] ++ sourcePhase ++ previous

private def fixedPointSearch (n depth : Nat) : Design :=
  let input := spanBits 0 n
  let mark := Gate.call 0 (spanBits 0 (n+1))
  let startPhase := [Gate.ctrl input 0 [.gphase (piAngle / 3)]]
  let targetPhase := [mark, Gate.phase (piAngle / 3) n, mark]
  ⟨[("search", n), ("mark", 1)], fixedPointWord (hadamards input) startPhase targetPhase depth,
    [slot "marked_xor" [("search", n), ("mark", 1)] .xorOracle], some "search"⟩

/-- Amplify the good subspace indicated by an explicit success wire. -/
private def amplitudeStep (input : List Nat) (success : Nat) (prepare : Word) : Word :=
  [Gate.z success, .adj prepare] ++ basisSign (input ++ [success]) 0 ++ prepare ++ [.gphase piAngle]

private def amplitudeAmplification (n iterations : Nat) : Design :=
  let input := spanBits 0 n
  let prepare := [Gate.call 0 (input ++ [n])]
  ⟨[("data", n), ("success", 1)],
    prepare ++ [.loop iterations (amplitudeStep input n prepare)],
    [slot "prepare_amplitude" [("data", n), ("success", 1)]], some "success"⟩

private def quantumCounting (n precision : Nat) : Design :=
  let input := spanBits 0 n
  let phase := spanBits n precision
  ⟨[("search", n), ("estimate", precision)],
    hadamards input ++ estimate phase (.call 0 input :: diffusion input),
    [slot "counted_phase" [("search", n)] .phaseOracle], some "estimate"⟩

private def phaseEstimation (n precision : Nat) : Design :=
  let target := spanBits 0 n
  ⟨[("target", n), ("estimate", precision)], estimate (spanBits n precision) [.call 0 target],
    [slot "evolution" [("target", n)]], some "estimate"⟩

private def amplitudeEstimation (n precision : Nat) : Design :=
  let input := spanBits 0 n
  let prepare := [Gate.call 0 (input ++ [n])]
  ⟨[("data", n), ("success", 1), ("estimate", precision)],
    prepare ++ estimate (spanBits (n+1) precision) (amplitudeStep input n prepare),
    [slot "prepare_amplitude" [("data", n), ("success", 1)]], some "estimate"⟩

private def hadamardTest (n setting : Nat) : Design :=
  let bias := if setting % 2 == 0 then [Gate.phase (-piAngle/2) n] else []
  ⟨[("target", n), ("probe", 1)],
    [Gate.h n, .ctrl [n] 1 [.call 0 (spanBits 0 n)]] ++ bias ++ [.h n],
    [slot "overlap_unitary" [("target", n)]], some "probe"⟩

private def swapTest (n _ : Nat) : Design :=
  let swaps := (List.range n).flatMap fun i => exchangeBits i (n+i)
  ⟨[("left", n), ("right", n), ("probe", 1)],
    [.h (2*n), .ctrl [2*n] 1 swaps, .h (2*n)], [], some "probe"⟩

private def destructiveSwap (n _ : Nat) : Design :=
  let bellMeasure := (List.range n).flatMap fun i => [cnot i (n+i), .h i]
  ⟨[("bell_readout", 2*n)], bellMeasure, [], some "bell_readout"⟩

private def traceTest (n setting : Nat) : Design :=
  let purification := (List.range n).flatMap fun i => [Gate.h i, cnot i (n+i)]
  let probe := 2*n
  let bias := if setting % 2 == 0 then [Gate.phase (-piAngle/2) probe] else []
  ⟨[("target", n), ("purification", n), ("probe", 1)],
    purification ++ [.h probe, .ctrl [probe] 1 [.call 0 (spanBits 0 n)]] ++ bias ++ [.h probe],
    [slot "trace_unitary" [("target", n)]], some "probe"⟩

private def bentHiddenShift (n _ : Nat) : Design :=
  let width := 2 * (n/2)
  let input := spanBits 0 width
  let mix := hadamards input
  ⟨[("shift", width)], mix ++ [.call 0 input] ++ mix ++ [.call 1 input] ++ mix,
    [slot "shifted_bent_phase" [("input", width)] .phaseOracle,
     slot "dual_bent_phase" [("input", width)] .phaseOracle], some "shift"⟩

private def signedForrelation (n _ : Nat) : Design :=
  let input := spanBits 0 n
  let mix := hadamards input
  let interference := mix ++ [.call 0 input] ++ mix ++ [.call 1 input] ++ mix
  ⟨[("input", n), ("probe", 1)], [.h n, .ctrl [n] 1 interference, .h n],
    [slot "first_phase" [("input", n)] .phaseOracle,
     slot "second_phase" [("input", n)] .phaseOracle], some "probe"⟩

private def cyclicPeriodFinding (n _ : Nat) : Design :=
  let exponent := spanBits 0 n
  ⟨[("exponent", n), ("value", n)],
    hadamards exponent ++ [.call 0 (spanBits 0 (2*n)), .adj (qft exponent)],
    [slot "cyclic_function_xor" [("exponent", n), ("value", n)] .xorOracle], some "exponent"⟩

/-- Cyclic bit rotation implements multiplication by two modulo `2^n-1`
on valid residues. The remaining bit string is a fixed point of the permutation. -/
private def multiplyTwo (n : Nat) : Word :=
  (List.range (n - 1)).flatMap fun i => exchangeBits 0 (i+1)

private def quantumOrderFinding (n precision : Nat) : Design :=
  ⟨[("residue", n), ("estimate", precision)],
    .x 0 :: estimate (spanBits n precision) (multiplyTwo n), [], some "estimate"⟩

private def discreteLogSampling (n precision : Nat) : Design :=
  let left := spanBits 0 precision
  let right := spanBits precision precision
  let group := spanBits (2*precision) n
  ⟨[("fourier_sample", 2*precision), ("group", n)],
    [.x (2*precision)] ++ hadamards (left ++ right) ++
      powers left [.call 0 group] ++ powers right [.call 1 group] ++
      [.adj (qft left), .adj (qft right)],
    [slot "multiply_generator" [("group", n)], slot "multiply_element" [("group", n)]],
    some "fourier_sample"⟩

private def hiddenLinearFunction (n diagonal : Nat) : Design :=
  let input := spanBits 0 n
  let quadratic := (List.range (n-1)).map fun i => Gate.ctrl [i] 1 [.z (i+1)]
  let linear := (List.range n).filterMap fun i =>
    if diagonal.testBit i then some (Gate.phase (piAngle/2) i) else none
  ⟨[("solution", n)], hadamards input ++ quadratic ++ linear ++ hadamards input, [], some "solution"⟩

/-- Query and spectral algorithms with executable preparations, oracle calls, and readouts. -/
def queries : List Algorithm :=
  [⟨"deutsch-jozsa", "Distinguish constant and balanced functions with a phase query.", deutschJozsa⟩,
   ⟨"bernstein-vazirani", "Recover the hidden parity string with an XOR query.", bernsteinVazirani⟩,
   ⟨"simon", "Sample the orthogonal complement of a hidden binary period.", simonSample⟩,
   ⟨"grover", "Reflect about the marked subspace and the uniform state.", groverSearch⟩,
   ⟨"fixed-point-search", "Use the recursive pi/3 fixed-point search with a cleaned mark wire.", fixedPointSearch⟩,
   ⟨"amplitude-amplification", "Amplify a success wire using supplied state preparation.", amplitudeAmplification⟩,
   ⟨"quantum-counting", "Estimate both eigenphases of the uniform-state Grover iterate.", quantumCounting⟩,
   ⟨"phase-estimation", "Read a supplied unitary eigenphase using controlled binary powers.", phaseEstimation⟩,
   ⟨"amplitude-estimation", "Estimate a preparation's success amplitude with Fourier phase readout.", amplitudeEstimation⟩,
   ⟨"hadamard-test", "Read the real overlap for odd k and the imaginary overlap for even k.", hadamardTest⟩,
   ⟨"swap-test", "Estimate state overlap with a coherently controlled swap.", swapTest⟩,
   ⟨"destructive-swap-test", "Bell-analyze pairs and recover overlap from their parity.", destructiveSwap⟩,
   ⟨"dqc1-trace", "Estimate the normalized trace using a purified maximally mixed register.", traceTest⟩,
   ⟨"bent-hidden-shift", "Recover a shift using the shifted bent function and its unshifted dual.", bentHiddenShift⟩,
   ⟨"signed-forrelation", "Read the signed two-function forrelation amplitude by interference.", signedForrelation⟩,
   ⟨"cyclic-period-finding", "Fourier-sample the periodic cyclic XOR table for classical period recovery.", cyclicPeriodFinding⟩,
   ⟨"quantum-order-finding", "Fourier-sample the order of two modulo the Mersenne modulus.", quantumOrderFinding⟩,
   ⟨"abelian-discrete-log", "Fourier-sample two exponents of commuting group multipliers for classical recovery.", discreteLogSampling⟩,
   ⟨"hidden-linear-function", "Sample a linear representative of the quadratic form on a binary path.", hiddenLinearFunction⟩]

end OracqVerify.AlgorithmCircuits
