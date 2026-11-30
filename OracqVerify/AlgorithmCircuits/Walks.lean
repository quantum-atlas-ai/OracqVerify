module

public import OracqVerify.AlgorithmCircuits.Queries

/-! Static coined, coined-search, reflection, and continuous-time quantum walks. -/

public section

namespace OracqVerify.AlgorithmCircuits

open QueryGates

/-- Increment a little-endian word modulo its capacity, processing carries high to low. -/
private abbrev increment := Kernel.increment

private def conditionalShift (position : List Nat) (coin : Nat) : Word :=
  let plus := increment position
  [.ctrl [coin] 0 plus, .ctrl [coin] 1 [.adj plus]]

private def coinedCycle (n rounds : Nat) : Design :=
  let position := spanBits 0 n
  ⟨[("position", n), ("coin", 1)],
    [.loop rounds (.h n :: conditionalShift position n)], [], some "position"⟩

private def splitStep (n rounds : Nat) : Design :=
  let plus := increment (spanBits 0 n)
  let step := [Gate.ry (piAngle/3) n, .ctrl [n] 0 plus,
    .ry (-piAngle/2) n, .ctrl [n] 1 [.adj plus]]
  ⟨[("position", n), ("coin", 1)], [.loop rounds step], [], some "position"⟩

private def alternateGrid (n rounds : Nat) : Design :=
  let coin := 2*n
  let step := [Gate.h coin] ++ conditionalShift (spanBits 0 n) coin ++
    [.h coin] ++ conditionalShift (spanBits n n) coin
  ⟨[("position", 2*n), ("coin", 1)], [.loop rounds step], [], some "position"⟩

/-- Two edge matchings on the even cycle alternate without introducing a coin. -/
private def staggeredCycle (n rounds : Nat) : Design :=
  let translation := increment (spanBits 0 n)
  let step := [Gate.ry (piAngle/2) 0, .adj translation, .ry (piAngle/2) 0] ++ translation
  ⟨[("position", n)], [.loop rounds step], [], some "position"⟩

/-- A positive-width binary storage for a set of direction labels. -/
private def coinWidth (directions : Nat) : Nat := max 1 (directions - 1).log2.succ

/-- Prepare the uniform superposition of valid directions, splitting each binary prefix
according to its numbers of valid descendants. Padded labels start with zero amplitude. -/
private def prepareCoin (bits : List Nat) (directions : Nat) : Word :=
  bits.zipIdx.reverse.flatMap fun (wire, index) =>
    let higher := bits.drop (index+1)
    let block := 2^index
    (List.range (2 ^ higher.length)).filterMap fun label =>
      let first := label * (2*block)
      let left := min block (directions - first)
      let right := min block (directions - (first+block))
      if right == 0 then none else
        let angle := 2 * Float.acos (Float.sqrt (left.toFloat / (left+right).toFloat))
        let gate := Gate.ry (positiveAngle angle) wire
        some (if higher.isEmpty then gate else .ctrl higher label [gate])

private def coinReflection (coin : List Nat) (prepare : Word) : Word :=
  [.adj prepare] ++ basisSign coin 0 ++ prepare ++ [.gphase piAngle]

private def cubeShift (n : Nat) (coin : List Nat) : Word :=
  (List.range n).map fun axis => Gate.ctrl coin axis [.x axis]

private def coinedHypercube (n rounds : Nat) : Design :=
  let width := coinWidth n
  let coin := spanBits n width
  let prepare := prepareCoin coin n
  ⟨[("position", n), ("coin", width)],
    prepare ++ [.loop rounds (coinReflection coin prepare ++ cubeShift n coin)],
    [], some "position"⟩

/-- A direction names an unordered transposition. Exchanging an occupied and an empty
label moves along a Johnson edge. Equal occupancies produce the lazy self-loops. -/
private def johnsonWalk (n rounds : Nat) : Design :=
  let pairs := (List.range n).flatMap fun left =>
    (List.range (n-left-1)).map fun offset => (left, left+offset+1)
  let width := coinWidth pairs.length
  let coin := spanBits n width
  let prepare := prepareCoin coin pairs.length
  let shift := pairs.zipIdx |>.map fun ((left,right), dir) =>
    Gate.ctrl coin dir (exchangeBits left right)
  ⟨[("subset", n), ("coin", width)],
    (spanBits 0 (n/2)).map Gate.x ++ prepare ++ [.loop rounds (coinReflection coin prepare ++ shift)],
    [], some "subset"⟩

private def completeGraph (n rounds : Nat) : Design :=
  let destination := spanBits n n
  let shift := (List.range n).flatMap fun i => exchangeBits i (n+i)
  ⟨[("position", n), ("destination", n)],
    [.loop rounds (diffusion destination ++ shift)], [], some "position"⟩

private def transitionReflection (prepare : Gate) (blank : List Nat) : Word :=
  [Gate.adj [prepare]] ++ basisSign blank 0 ++ [prepare, .gphase piAngle]

private def szegedyWalk (n rounds : Nat) : Design :=
  let left := spanBits 0 n
  let right := spanBits n n
  let ports := [("left", n), ("right", n)]
  let row := Gate.call 0 (left ++ right)
  let column := Gate.call 1 (left ++ right)
  ⟨ports, row :: [.loop rounds (transitionReflection row right ++ transitionReflection column left)],
    [slot "prepare_transition_row" ports, slot "prepare_transition_column" ports], some "left"⟩

private def mnrsSearch (n rounds : Nat) : Design :=
  let left := spanBits 0 n
  let edge := spanBits 0 (2*n)
  let phase := spanBits (2*n) n
  let step := estimate phase [.call 1 edge]
  let reflectStationary := step ++ basisSign phase 0 ++ [.adj step, .gphase piAngle]
  let edgePorts := [("position", n), ("neighbor", n)]
  ⟨edgePorts ++ [("phase_work", n)],
    [.call 0 edge, .loop rounds (.call 2 left :: reflectStationary)],
    [slot "prepare_stationary_edge" edgePorts, slot "walk_step" edgePorts,
     slot "mark_vertex" [("position", n)] .phaseOracle], some "position"⟩

/-- Reflect the prepared coin state at marked locations, then uncompute the predicate bit. -/
private def markedCoin (position coin : List Nat) (flag : Nat) (prepare : Word) : Word :=
  let query := Gate.call 0 (position ++ [flag])
  [query, .adj prepare, .ctrl (flag :: coin) 1 [.gphase piAngle]] ++ prepare ++ [query]

private def skwSearch (n rounds : Nat) : Design :=
  let position := spanBits 0 n
  let width := coinWidth n
  let coin := spanBits n width
  let flag := n+width
  let prepare := prepareCoin coin n
  let step := markedCoin position coin flag prepare ++ coinReflection coin prepare ++ cubeShift n coin
  ⟨[("position", n), ("coin", width), ("mark", 1)],
    hadamards position ++ prepare ++ [.loop rounds step],
    [slot "mark_vertex_xor" [("position", n), ("mark", 1)] .xorOracle], some "position"⟩

/-- Flip-flop translation on the two-dimensional torus. The low direction bit selects the
axis and the high bit selects the sign. Reversing the sign points back along the traversed edge. -/
private def flipFlopGrid (n : Nat) : Word :=
  let directions := spanBits (2*n) 2
  let x := increment (spanBits 0 n)
  let y := increment (spanBits n n)
  [.ctrl directions 0 x, .ctrl directions 1 y, .ctrl directions 2 [.adj x],
    .ctrl directions 3 [.adj y], .x (2*n+1)]

private def akrSearch (n rounds : Nat) : Design :=
  let position := spanBits 0 (2*n)
  let coin := spanBits (2*n) 2
  let flag := 2*n+2
  let mix := hadamards coin
  let step := markedCoin position coin flag mix ++ diffusion coin ++ flipFlopGrid n
  ⟨[("position", 2*n), ("direction", 2), ("mark", 1)],
    hadamards (position ++ coin) ++ [.loop rounds step],
    [slot "mark_site_xor" [("position", 2*n), ("mark", 1)] .xorOracle], some "position"⟩

private def tulsiSearch (n rounds : Nat) : Design :=
  let position := spanBits 0 (2*n)
  let coin := spanBits (2*n) 2
  let flag := 2*n+2
  let ancilla := flag+1
  let delta := Float.acos (1 / Float.sqrt ((2*n).toFloat))
  let rotation := positiveAngle (2*delta)
  let reflect := markedCoin position coin flag (hadamards coin)
  let walk := diffusion coin ++ flipFlopGrid n
  let step := [Gate.ry (-rotation) ancilla, .ctrl [ancilla] 1 reflect, .ry rotation ancilla,
    .ctrl [ancilla] 1 walk, .x ancilla, .z ancilla, .x ancilla]
  ⟨[("position", 2*n), ("direction", 2), ("mark", 1), ("walk_control", 1)],
    .x ancilla :: hadamards (position ++ coin) ++ [.loop rounds step],
    [slot "mark_site_xor" [("position", 2*n), ("mark", 1)] .xorOracle], some "position"⟩

private def signedAngle (angle : Float) : Rat :=
  if angle < 0 then -(positiveAngle (-angle)) else positiveAngle angle

/-- Diagonalize the cycle adjacency with the QFT, then apply its cosine eigenvalues. -/
private def continuousCycle (n ticks : Nat) : Design :=
  let position := spanBits 0 n
  let size := 2^n
  let spectrum := (List.range size).map fun label =>
    let angle := 6.283185307179586 * label.toFloat / size.toFloat
    Gate.ctrl position label [.gphase (signedAngle (-Float.cos angle / 4))]
  ⟨[("position", n)], qft position ++ [.loop ticks spectrum, .adj (qft position)], [], some "position"⟩

/-- The hypercube adjacency is a sum of commuting Pauli X terms. -/
private def continuousHypercube (n ticks : Nat) : Design :=
  let position := spanBits 0 n
  ⟨[("position", n)], [.loop ticks (position.flatMap (rx (1/4)))], [], some "position"⟩

/-- Walk algorithms with explicit shifts, reflections, spectral phases, and readouts. -/
def walks : List Algorithm :=
  [⟨"coined-cycle-walk", "Apply a Hadamard coin and cyclic conditional translations.", coinedCycle⟩,
   ⟨"coined-hypercube-walk", "Reflect a coin over n directions and flip the selected axis.", coinedHypercube⟩,
   ⟨"split-step-walk", "Interleave two coin rotations with separate conditional translations.", splitStep⟩,
   ⟨"alternate-grid-walk", "Alternate one-coin shifts along the two independent torus axes.", alternateGrid⟩,
   ⟨"staggered-cycle-walk", "Rotate on the two edge matchings of a cycle without a coin.", staggeredCycle⟩,
   ⟨"szegedy-walk", "Alternate reflections about supplied transition rows and columns.", szegedyWalk⟩,
   ⟨"mnrs-walk-search", "Reflect near phase zero using controlled powers of a reversible walk.", mnrsSearch⟩,
   ⟨"johnson-coined-walk", "Swap selected membership bits while preserving subset cardinality.", johnsonWalk⟩,
   ⟨"skw-search", "Search a hypercube with the marked coin computed from an XOR predicate.", skwSearch⟩,
   ⟨"akr-grid-search", "Search a square torus with a flip-flop shift and a marked coin.", akrSearch⟩,
   ⟨"tulsi-grid-search", "Control the square-torus walk and its rotated marked reflection with an ancilla.", tulsiSearch⟩,
   ⟨"complete-graph-walk", "Diffuse over candidate destinations and swap the ordered edge endpoints.", completeGraph⟩,
   ⟨"continuous-cycle-walk", "Evolve the cycle adjacency by Fourier eigenphases at time k/8.", continuousCycle⟩,
   ⟨"continuous-hypercube-walk", "Evolve the hypercube adjacency by commuting rotations at time k/8.", continuousHypercube⟩]

end OracqVerify.AlgorithmCircuits
