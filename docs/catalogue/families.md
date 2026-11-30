# Circuit families

The catalogue contains 112 static circuit families. Use a family identifier with `algorithm-circuits source` or `algorithm-circuits rir`. The site search accepts both identifiers and words from the descriptions. [Generation guide](index.md)

## Queries and estimation

| Family identifier | Circuit and readout |
| --- | --- |
| `deutsch-jozsa` | Distinguish constant and balanced functions with a phase query. |
| `bernstein-vazirani` | Recover the hidden parity string with an XOR query. |
| `simon` | Sample the orthogonal complement of a hidden binary period. |
| `grover` | Reflect about the marked subspace and the uniform state. |
| `fixed-point-search` | Use the recursive pi/3 fixed-point search with a cleaned mark wire. |
| `amplitude-amplification` | Amplify a success wire using supplied state preparation. |
| `quantum-counting` | Estimate both eigenphases of the uniform-state Grover iterate. |
| `phase-estimation` | Read a supplied unitary eigenphase using controlled binary powers. |
| `amplitude-estimation` | Estimate a preparation's success amplitude with Fourier phase readout. |
| `hadamard-test` | Read the real overlap for odd k and the imaginary overlap for even k. |
| `swap-test` | Estimate state overlap with a coherently controlled swap. |
| `destructive-swap-test` | Bell-analyze pairs and recover overlap from their parity. |
| `dqc1-trace` | Estimate the normalized trace using a purified maximally mixed register. |
| `bent-hidden-shift` | Recover a shift using the shifted bent function and its unshifted dual. |
| `signed-forrelation` | Read the signed two-function forrelation amplitude by interference. |
| `cyclic-period-finding` | Fourier-sample the periodic cyclic XOR table for classical period recovery. |
| `quantum-order-finding` | Fourier-sample the order of two modulo the Mersenne modulus. |
| `abelian-discrete-log` | Fourier-sample two exponents of commuting group multipliers for classical recovery. |
| `hidden-linear-function` | Sample a linear representative of the quadratic form on a binary path. |

## Quantum walks

| Family identifier | Circuit and readout |
| --- | --- |
| `coined-cycle-walk` | Apply a Hadamard coin and cyclic conditional translations. |
| `coined-hypercube-walk` | Reflect a coin over n directions and flip the selected axis. |
| `split-step-walk` | Interleave two coin rotations with separate conditional translations. |
| `alternate-grid-walk` | Alternate one-coin shifts along the two independent torus axes. |
| `staggered-cycle-walk` | Rotate on the two edge matchings of a cycle without a coin. |
| `szegedy-walk` | Alternate reflections about supplied transition rows and columns. |
| `mnrs-walk-search` | Reflect near phase zero using controlled powers of a reversible walk. |
| `johnson-coined-walk` | Swap selected membership bits while preserving subset cardinality. |
| `skw-search` | Search a hypercube with the marked coin computed from an XOR predicate. |
| `akr-grid-search` | Search a square torus with a flip-flop shift and a marked coin. |
| `tulsi-grid-search` | Control the square-torus walk and its rotated marked reflection with an ancilla. |
| `complete-graph-walk` | Diffuse over candidate destinations and swap the ordered edge endpoints. |
| `continuous-cycle-walk` | Evolve the cycle adjacency by Fourier eigenphases at time k/8. |
| `continuous-hypercube-walk` | Evolve the hypercube adjacency by commuting rotations at time k/8. |

## Arithmetic and transforms

| Family identifier | Circuit and readout |
| --- | --- |
| `quantum-fourier-transform` | Positive-sign binary Fourier transform of input XOR k. |
| `haar-wavelet-transform` | Multiresolution Haar coefficients in a low-bit detail layout for input XOR k. |
| `draper-adder` | Fourier-space modular addition with the first operand XOR-offset by k. |
| `cuccaro-adder` | One-carry MAJ/UMA ripple addition with the first operand XOR-offset by k. |
| `schoolbook-multiply-accumulate` | Accumulate the full binary product; k XOR-offsets the left input. |
| `binary-polynomial-multiply` | Carryless polynomial convolution over F2; k XOR-offsets the left input. |
| `hamming-weight` | Count set bits of input XOR k into an initially zero binary counter. |
| `unsigned-comparison` | Mark unsigned left XOR k < right, preserving both comparator operands. |
| `reversible-insertion-sort` | Sort three n-bit words with three saved swap flags; k seeds the input bits. |
| `restoring-division` | Compute quotient and remainder by the fixed divisor 1+k mod (2^n-1). |
| `odd-constant-multiplication` | In-place multiplication by 2k+1 modulo 2^n. |
| `linear-feedback-shift-register` | Reversible Fibonacci shift register with k-selected taps iterated k times. |

## State preparation

| Family identifier | Circuit and readout |
| --- | --- |
| `cat-state-preparation` | Coherent GHZ fanout with relative phase pi/k. |
| `dicke-state-preparation` | Prepare the uniform superposition of strings of weight 1+(k-1) mod n. |
| `grover-rudolph-loading` | Load a linearly increasing density x+k using exact dyadic interval masses. |
| `bayesian-network-qsample` | Coherently sample a two-parent Bayesian network with k-selected conditionals. |
| `slater-determinant-preparation` | Apply k layers of orbital Givens rotations to an occupied Fock reference. |
| `graph-state-preparation` | Prepare a path graph state with k-selected distance chords. |
| `thermofield-double` | Purify independent thermal modes with odds 1/((k+1)(i+1)). |
| `coherent-ising-gibbs` | Prepare the square-root Gibbs law of an open Ising chain, wall probability 1/(k+2). |
| `amplitude-transduction` | Encode sin(pi*x/(2*k*2^n)) in amplitudes conditional on the success flag. |
| `unary-amplitude-loading` | Prepare a single excitation with probabilities proportional to k+i. |
| `quantum-read-only-memory` | Coherently XOR the fixed n-bit lookup table f(a)=a^2+k into the word. |
| `hidden-markov-sampling` | Coherently generate n hidden states and noisy observed emissions. |

## Hamiltonian simulation

| Family identifier | Circuit and readout |
| --- | --- |
| `ising-product-formula` | First-order real-time simulation of a transverse-field Ising chain for time one with k slices. |
| `heisenberg-strang` | Symmetric second-order product formula for open XXX exchange, time one with k slices. |
| `hubbard-jordan-wigner` | Trotterize spinful nearest-neighbor hopping and on-site U=2 for k steps. |
| `split-operator-schrodinger` | Strang split between position potential and signed Fourier kinetic energy. |
| `toric-code-evolution` | Exponentiate the commuting toric-code Hamiltonian at time 1/k on an n by n torus. |
| `qdrift` | Draw k reproducible Pauli exponentials from the equal-weight Ising Hamiltonian. |
| `imaginary-time-filter` | Herald an Ising Gibbs amplitude filter with one flag per bond, wall weight 1/sqrt(k+1). |
| `density-matrix-exponentiation` | Couple the system to k independent caller-supplied density copies by partial SWAP. |
| `fermionic-swap-network` | Route every orbital pair through a hopping/density interaction and a fermionic exchange. |
| `quantum-kicked-top` | Apply k collective y rotations and all-to-all one-axis twisting kicks (global phase omitted). |
| `digitized-quantum-annealing` | Interpolate the X driver into a longitudinally pinned Ising objective over k slices. |

## Variational algorithms

| Family identifier | Circuit and readout |
| --- | --- |
| `maxcut-qaoa` | Alternate path MaxCut phase separation and transverse mixers for k layers. |
| `independent-set-alternating-operator` | Controlled mixers stay in the path-independent-set subspace. |
| `balanced-bisection-xy-qaoa` | Optimize a path cut with a particle-number conserving XY mixer. |
| `variational-eigensolver-shot` | For depth d, settings k=2d-1 and 2d measure ZZ bonds and X fields of the same trial state. |
| `unitary-coupled-cluster-singles` | Trotterized parity-corrected orbital excitations from a Hartree-Fock determinant. |
| `quantum-kernel-estimation` | Zero-frequency of a compute/uncompute ZZ feature map estimates a squared kernel. |
| `data-reuploading-classifier` | Encode a feature vector between variational layers and read a Z label on bit zero. |
| `quantum-convolutional-network` | Reduce an input through convolution and deferred conditional pooling until a single label remains. |
| `quantum-autoencoder` | Encode supplied examples and estimate compression loss by all-zero trash fidelity. |
| `quantum-circuit-born-machine` | Sample the joint distribution of a k-layer entangling Born model. |
| `quantum-geometric-tensor-shot` | Estimate Re <X_0 Z_last> for the generator covariance metric; subtract one-point means on host. |
| `parameter-shift-gradient` | Sample a coherent pair of shifted circuits; half the conditional expectation difference gives the gradient. |

## Spectral algorithms and block encodings

| Family identifier | Circuit and readout |
| --- | --- |
| `jordan-gradient-estimation` | Estimate both components of an affine phase-oracle gradient on two n-bit grids. |
| `hhl-grid-linear-solver` | Solve a positive grid-spectrum system on supplied RHS with k+1 phase bits and heralded reciprocal rotation. |
| `quantum-signal-processing` | Single-qubit degree-k signal transformation at signal rotation pi/n. |
| `singular-value-transformation` | Alternating block and adjoint with k projector phases for a square zero-signal block. |
| `linear-combination-of-unitaries` | Herald (k U + V)/(k+1) with a single PREPARE/SELECT/UNPREPARE selector. |
| `hamiltonian-qubitization` | Iterate the signal reflection and two-involution projected-unitary walk k times. |
| `rodeo-eigenstate-filter` | Postselect all flags zero for a product of k finite-time eigenphase filters centered at pi/4. |
| `circulant-block-encoding` | Herald a normalized two-tap convolution (I+k S)/(1+k) with cyclic shift S. |
| `truncated-taylor-simulation` | Degree-two evolution for an involution at time 1/k, heralded with LCU normalization. |

## Measurement and sampling

| Family identifier | Circuit and readout |
| --- | --- |
| `local-pauli-shadows` | One local Pauli measurement setting on supplied input; PRNG seed k fixes all bases. |
| `choi-process-tomography` | Measure the Choi state of a supplied unitary process in base-three Pauli setting k-1. |
| `bell-difference-sampling` | Bell-measure two independent pairs of identical pure states, then return their XOR. |
| `virtual-distillation` | Measure Re Tr(Z_0 rho^(k+1)) on supplied identical copies by cyclic interference. |
| `hahn-spin-echo` | Sample collective Hahn echo survival after k refocusing cycles. |
| `randomized-mirror-benchmark` | Execute a reproducible length-nk Clifford generator word and its inverse; measure survival. |
| `cross-entropy-benchmark` | Sample a random brickwork circuit for comparison with its ideal output probabilities. |
| `iqp-sampling` | Sample a commuting diagonal degree-three phase polynomial between Hadamard layers. |
| `ghz-phase-interferometry` | Measure a collective phase after k sensing periods with GHZ preparation and decoding. |

## Communication and error correction

| Family identifier | Circuit and readout |
| --- | --- |
| `quantum-teleportation` | Teleport payload qubits with Bell records and deferred corrections. |
| `superdense-coding` | Encode and recover two classical bits per Bell pair and transmitted qubit. |
| `entanglement-swapping` | Entangle the remote ends by Bell analysis and relay corrections. |
| `bbpssw-distillation` | Run k bilateral-CNOT recurrence rounds and keep on matching test outcomes. |
| `dejmps-distillation` | Run k recurrence rounds with opposite basis rotations before bilateral parity selection. |
| `ghz-secret-sharing` | Encode a bit as the parity of n+1 GHZ phase shares. |
| `bb84` | Prepare and measure in supplied rectilinear or diagonal bases across a channel. |
| `bbm92` | Sample both halves of Bell pairs in the supplied key-sifting bases. |
| `ghz-mermin-test` | Measure a GHZ state in an XXX or even-Y Mermin setting selected by k. |
| `quantum-one-time-pad` | Apply and undo per-wire X and Z keys around a supplied channel. |
| `repetition-error-correction` | Recover one X error per round with fresh parity syndromes for k rounds. |
| `shor-error-correction` | Correct one Pauli error per round using k fresh pairs of Shor syndrome registers. |
| `steane-error-correction` | Correct one Pauli error per round with fresh Hamming syndromes for k rounds. |
| `four-qubit-error-detection` | Measure XXXX and ZZZZ on k parallel four-qubit blocks to flag Pauli errors. |
