module

public import OracqVerify.AlgorithmCircuits.Queries

/-! Coherent communication, entanglement processing, and error-control protocols. -/

public section

namespace OracqVerify.AlgorithmCircuits

open QueryGates

private def bell (a b : Nat) : Word := [.h a, cnot a b]

private def cz (a b : Nat) : Gate := .ctrl [a] 1 [.z b]

/-- Bell-basis analysis with corrections deferred to coherent controls. -/
private def teleportCorrection (a b receiver : Nat) : Word :=
  [cnot a b, .h a, cnot b receiver, cz a receiver]

private def teleport (n _ : Nat) : Design :=
  let stations := (List.range n).flatMap fun i =>
    bell (n+i) (2*n+i) ++ teleportCorrection i (n+i) (2*n+i)
  ⟨[("payload", n), ("alice_half", n), ("bob", n)], stations, [], some "bob"⟩

private def denseCoding (n _ : Nat) : Design :=
  let stations := (List.range n).flatMap fun i =>
    let sender := 2*n+i
    let receiver := 3*n+i
    bell sender receiver ++ [cnot (n+i) sender, cz i sender, cnot sender receiver, .h sender]
  ⟨[("message", 2*n), ("decoded", 2*n)], stations, [], some "decoded"⟩

private def swapping (n _ : Nat) : Design :=
  let stations := (List.range n).flatMap fun i =>
    bell i (n+i) ++ bell (2*n+i) (3*n+i) ++ teleportCorrection (n+i) (2*n+i) (3*n+i)
  ⟨[("left", n), ("relay", 2*n), ("right", n)], stations, [], some "relay"⟩

private def pairSlots : List Qatlib.Concepts.CircuitExport.Slot :=
  [slot "prepare_source_pair" [("pair", 2)], slot "prepare_test_pair" [("pair", 2)]]

/-- A retained source pair is combined with a fresh test pair in each recurrence round. -/
private def distillation (basisChange : Nat → Nat → Word) (rounds : Nat) : Design :=
  let steps := (List.range rounds).flatMap fun round =>
    let alice := 2 + 2*round
    let bob := alice + 1
    [Gate.call 1 [alice,bob]] ++ basisChange 0 1 ++ basisChange alice bob ++
      [cnot 0 alice, cnot 1 bob]
  ⟨[("source_pair", 2), ("test_pairs", 2*rounds)],
    .call 0 [0,1] :: steps, pairSlots, some "test_pairs"⟩

private def bbpssw (_ rounds : Nat) : Design := distillation (fun _ _ => []) rounds

private def dejmps (_ rounds : Nat) : Design :=
  distillation (fun a b => rx (piAngle/2) a ++ rx (-piAngle/2) b) rounds

private def ghz (a b c : Nat) : Word := [.h a, cnot a b, cnot a c]

private def secretSharing (n _ : Nat) : Design :=
  let parties := n+1
  let shares := spanBits 1 parties
  let state := Gate.h 1 :: (spanBits 2 (parties-1)).map (cnot 1)
  ⟨[("secret", 1), ("shares", parties)], state ++ [cz 0 1] ++ hadamards shares, [], some "shares"⟩

private def basisRotation (basisBit target : Nat) : Gate := .ctrl [basisBit] 1 [.h target]

private def prepareMeasure (n _ : Nat) : Design :=
  let signal := spanBits (3*n) n
  let encode := (List.range n).flatMap fun i => [cnot i (3*n+i), basisRotation (n+i) (3*n+i)]
  let decode := (List.range n).map fun i => basisRotation (2*n+i) (3*n+i)
  ⟨[("key", n), ("alice_basis", n), ("bob_basis", n), ("received", n)],
    encode ++ [.call 0 signal] ++ decode, [slot "channel" [("signal", n)]], some "received"⟩

private def entanglementKey (n _ : Nat) : Design :=
  let preparation := (List.range n).flatMap fun i => bell (2*n+i) (3*n+i)
  let analyze := (List.range n).flatMap fun i =>
    [basisRotation i (2*n+i), basisRotation (n+i) (3*n+i)]
  ⟨[("alice_basis", n), ("bob_basis", n), ("outcomes", 2*n)],
    preparation ++ [.call 0 (spanBits (3*n) n)] ++ analyze,
    [slot "channel" [("signal", n)]], some "outcomes"⟩

private def mermin (_ setting : Nat) : Design :=
  let mask := (#[0,3,5,6] : Array Nat)[setting % 4]?.getD 0
  let analysis := (List.range 3).flatMap fun i =>
    (if mask.testBit i then [Gate.phase (-piAngle/2) i] else []) ++ [.h i]
  ⟨[("outcomes", 3)], ghz 0 1 2 ++ analysis, [], some "outcomes"⟩

private def pad (n _ : Nat) : Design :=
  let mask := (List.range n).flatMap fun i => [cnot (n+i) i, cz (2*n+i) i]
  ⟨[("message", n), ("x_key", n), ("z_key", n)],
    mask ++ [.call 0 (spanBits 0 n), .adj mask], [slot "channel" [("signal", n)]], some "message"⟩

private def noise (width : Nat) : List Qatlib.Concepts.CircuitExport.Slot :=
  [slot "pauli_noise" [("block", width)]]

private def fanout (first second third : Nat) : Word :=
  [cnot first second, cnot first third]

/-- Extract two pairwise parities and correct the single X error their pattern locates. -/
private def recoverTriple (first second third syndrome : Nat) : Word :=
  [cnot first syndrome, cnot second syndrome, cnot first (syndrome+1), cnot third (syndrome+1),
    .ctrl [syndrome, syndrome+1] 3 [.x first],
    .ctrl [syndrome, syndrome+1] 1 [.x second],
    .ctrl [syndrome, syndrome+1] 2 [.x third]]

private def repetition (_ rounds : Nat) : Design :=
  let encode := fanout 0 1 2
  let body := (List.range rounds).flatMap fun round =>
    encode ++ [.call 0 [0,1,2]] ++ recoverTriple 0 1 2 (3+2*round) ++ [.adj encode]
  ⟨[("payload", 1), ("redundant", 2), ("syndrome", 2*rounds)], body, noise 3, some "payload"⟩

private def shor (_ rounds : Nat) : Design :=
  let spread := fanout 0 3 6
  let mix := hadamards [0,3,6]
  let blocks := (List.range 3).flatMap fun i => fanout (3*i) (3*i+1) (3*i+2)
  let body := (List.range rounds).flatMap fun round =>
    let bitSyndrome := 9+6*round
    let phaseSyndrome := 9+6*rounds+2*round
    let repairXs := (List.range 3).flatMap fun i => recoverTriple (3*i) (3*i+1) (3*i+2) (bitSyndrome+2*i)
    spread ++ mix ++ blocks ++ [.call 0 (spanBits 0 9)] ++ repairXs ++
      [.adj blocks] ++ mix ++ recoverTriple 0 3 6 phaseSyndrome ++ [.adj spread]
  ⟨[("payload", 1), ("redundant", 8), ("bit_syndrome", 6*rounds), ("phase_syndrome", 2*rounds)],
    body, noise 9, some "payload"⟩

/-- Physical coordinates named by the nonzero Hamming columns. The first physical qubit
is the decoded logical bit. The next three start as the independent generator coordinates. -/
private def hammingColumns : List Nat := [3,1,2,4,5,6,7]

private def prepareSteane : Word :=
  let mix := hadamards [1,2,3]
  let logicalX := [cnot 0 4, cnot 0 5]
  let generators := (List.range 3).flatMap fun row =>
    hammingColumns.zipIdx.filterMap fun (column, wire) =>
      if column.testBit row && wire != row+1 then some (cnot (row+1) wire) else none
  mix ++ logicalX ++ generators

private def repairHamming (syndrome : Nat) : Word :=
  let parityChecks := (List.range 3).flatMap fun row =>
    hammingColumns.zipIdx.filterMap fun (column, wire) =>
      if column.testBit row then some (cnot wire (syndrome+row)) else none
  let corrections := hammingColumns.zipIdx.map fun (column, wire) =>
    Gate.ctrl (spanBits syndrome 3) column [.x wire]
  parityChecks ++ corrections

private def steane (_ rounds : Nat) : Design :=
  let code := spanBits 0 7
  let h := hadamards code
  let body := (List.range rounds).flatMap fun round =>
    let bitSyndrome := 7+3*round
    let phaseSyndrome := 7+3*rounds+3*round
    prepareSteane ++ [.call 0 code] ++ repairHamming bitSyndrome ++ h ++
      repairHamming phaseSyndrome ++ h ++ [.adj prepareSteane]
  ⟨[("payload", 1), ("redundant", 6), ("bit_syndrome", 3*rounds), ("phase_syndrome", 3*rounds)],
    body, noise 7, some "payload"⟩

private def fourQubit (_ blocks : Nat) : Design :=
  let body := (List.range blocks).flatMap fun block =>
    let first := 2*block
    let second := first+1
    let parity := 2*blocks+first
    let branch := parity+1
    let syndrome := 4*blocks+first
    let code := [first,second,parity,branch]
    let encode := [Gate.h branch, cnot first parity, cnot second parity,
      cnot branch first, cnot branch second, cnot branch parity]
    let xBasis := hadamards code
    let checkZZZZ := code.map fun wire => cnot wire syndrome
    let checkXXXX := xBasis ++ (code.map fun wire => cnot wire (syndrome+1)) ++ xBasis
    encode ++ [.call 0 code] ++ checkZZZZ ++ checkXXXX ++ [.adj encode]
  ⟨[("payload", 2*blocks), ("redundant", 2*blocks), ("syndrome", 2*blocks)],
    body, noise 4, some "syndrome"⟩

/-- Communication experiments, host-postselected entanglement processing, and coherent QEC. -/
def protocols : List Algorithm :=
  [⟨"quantum-teleportation", "Teleport payload qubits with Bell records and deferred corrections.", teleport⟩,
   ⟨"superdense-coding", "Encode and recover two classical bits per Bell pair and transmitted qubit.", denseCoding⟩,
   ⟨"entanglement-swapping", "Entangle the remote ends by Bell analysis and relay corrections.", swapping⟩,
   ⟨"bbpssw-distillation", "Run k bilateral-CNOT recurrence rounds and keep on matching test outcomes.", bbpssw⟩,
   ⟨"dejmps-distillation", "Run k recurrence rounds with opposite basis rotations before bilateral parity selection.", dejmps⟩,
   ⟨"ghz-secret-sharing", "Encode a bit as the parity of n+1 GHZ phase shares.", secretSharing⟩,
   ⟨"bb84", "Prepare and measure in supplied rectilinear or diagonal bases across a channel.", prepareMeasure⟩,
   ⟨"bbm92", "Sample both halves of Bell pairs in the supplied key-sifting bases.", entanglementKey⟩,
   ⟨"ghz-mermin-test", "Measure a GHZ state in an XXX or even-Y Mermin setting selected by k.", mermin⟩,
   ⟨"quantum-one-time-pad", "Apply and undo per-wire X and Z keys around a supplied channel.", pad⟩,
   ⟨"repetition-error-correction", "Recover one X error per round with fresh parity syndromes for k rounds.", repetition⟩,
   ⟨"shor-error-correction", "Correct one Pauli error per round using k fresh pairs of Shor syndrome registers.", shor⟩,
   ⟨"steane-error-correction", "Correct one Pauli error per round with fresh Hamming syndromes for k rounds.", steane⟩,
   ⟨"four-qubit-error-detection", "Measure XXXX and ZZZZ on k parallel four-qubit blocks to flag Pauli errors.", fourQubit⟩]

end OracqVerify.AlgorithmCircuits
