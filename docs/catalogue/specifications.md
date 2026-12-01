# Specifications checked for the circuit catalogue

Each entry describes a numerical assertion on the **exported catalogue circuit** at (n,k) = (2,2) and (3,3). N denotes 2^n. Unspecified registers start at zero. A named oracle or channel is the concrete provider used in that test. The simulator exposes amplitudes as well as terminal probabilities, so each entry identifies the quantity compared. The common numerical comparison uses absolute tolerance 2 × 10⁻⁹ and checks normalization. The error-correction support tests examine amplitudes above 10⁻⁹.

For every instance, public CI also checks RIR validity, entry name, ordered ports, readout register and declared slot names. A separate acceptance run checked translation of each of the 224 serialized source/RIR pairs. These translation checks preserve the submitted source semantics. An algorithm-level guarantee additionally needs a theorem connecting the same builder or accepted artifact to an independent specification under explicit hypotheses. [Acceptance runner](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/test_catalogue.py#L94) · [Translation results](../results.md#separate-integration-results)

The public theorem registry illustrates that distinction. For any positive width, the registered Deutsch–Jozsa XOR generator makes one query and distinguishes constant from balanced functions with certainty under its oracle promise. For the registered two-bit Grover generator, one iteration from zero returns the selected one of four addresses under its phase oracle. The catalogue has distinct constructors and interfaces for these names. Its entries below report the checks run on those constructors. The QPE error theorem and Simon host example also concern the particular programs described on the results page. [Deutsch–Jozsa theorem](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/OracqVerify/Generators/DeutschJozsa.lean#L107) · [Grover theorem](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/OracqVerify/Generators/Grover.lean#L43) · [QPE and Simon results](../results.md#phase-estimation-readout)

## Queries and estimation

### `deutsch-jozsa`

The phase oracle negates odd inputs. The entire input-register distribution is concentrated on label 1. The registered XOR-oracle theorem described above uses a separate generator. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L108)

### `bernstein-vazirani`

The XOR oracle computes parity with the all-ones mask. The input register returns that mask with probability one and the answer register returns zero. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L110)

### `simon`

The XOR table clears the low input bit, giving hidden period 1. The input marginal is uniform on even labels and zero on odd labels. This check ends at the Fourier sample. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L114)

### `grover`

With only the all-ones label marked, its probability after k iterations equals sin²((2k+1)θ), where sin²θ = 1/N. A separate 128-wire export checks a single repeat of 1,000,000 iterations structurally. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L118) · [Scale check](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/test_catalogue.py#L135)

### `fixed-point-search`

With one marked label and an XOR flag, depth k gives marked probability 1 − (1 − 1/N)^(3^k). The mark flag returns zero with probability one. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L120)

### `amplitude-amplification`

The supplied preparation puts probability 0.2 on the success flag. After k iterations its measured probability equals sin²((2k+1)θ), with sin²θ = 0.2. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L128)

### `quantum-counting`

For one marked label, every estimate-bin probability equals the equal mixture of the Fourier phase distributions at +2θ and −2θ, with sin²θ = 1/N. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L124)

### `phase-estimation`

For target basis label 1 and a 0.375-radian phase gate on its low bit, all 2^k estimate probabilities agree with the discrete Fourier prediction. The separate QPE certificate has its own source and hypotheses. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L141)

### `amplitude-estimation`

For a preparation with success probability 0.2, the full estimate marginal equals the equal mixture of the Fourier distributions at +2θ and −2θ, with sin²θ = 0.2. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L128)

### `hadamard-test`

On target label 1 with phase 0.375, twice the probe-zero probability minus one equals the real part of exp(0.375i) for odd k and its imaginary part for even k. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L143)

### `swap-test`

For orthogonal basis inputs 0 and 1, both probe outcomes have probability one half. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L148)

### `destructive-swap-test`

For the packed pair of orthogonal basis states 0 and 1, the parity-weighted mean of the Bell outcomes is zero. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L150)

### `dqc1-trace`

For a 0.375-radian phase on one target bit, twice the probe-zero probability minus one equals the selected component of the normalized trace (1 + exp(0.375i))/2. Odd k selects the real part and even k the imaginary part. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L146)

### `bent-hidden-shift`

With paired-bit inner-product phases and an all-ones shift, the entire marginal returns that shift. The effective even width is 2 in both parameter sweeps. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L160)

### `signed-forrelation`

The first oracle applies no sign and the second negates only label zero. The probe-zero probability equals (1 − 1/√N)/2, including the sign of the interference term. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L164)

### `cyclic-period-finding`

The function table returns the input modulo N/2. The exponent marginal is uniform on even labels, as predicted for this period. The comparison ends before classical period recovery. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L169)

### `quantum-order-finding`

For powers of two modulo 2^n − 1, the estimate marginal equals the equal mixture of n Fourier phase distributions at 2πj/n. This tests the sampling stage. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L172)

### `abelian-discrete-log`

The bound group operations add 1 and 3 modulo N. The joint exponent distribution matches a two-dimensional Fourier calculation after summing over the group register. The comparison covers sampling. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L180)

### `hidden-linear-function`

The test enumerates the kernel of the path quadratic form with diagonal mask k. The output is uniform on the labels satisfying all induced parity equations and zero elsewhere. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L188)


## Quantum walks

### `coined-cycle-walk`

Starting at position and coin zero, every joint amplitude agrees after k Hadamard coins and opposite cyclic shifts of the two coin components. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L237)

### `coined-hypercube-walk`

From the origin with a uniform direction coin, every amplitude agrees after k coin reflections about the direction mean and shifts flipping the selected position bit. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L271)

### `split-step-walk`

From the origin with coin zero, every amplitude matches k rounds of a π/3 Y rotation, forward shift of coin zero, −π/2 Y rotation and backward shift of coin one. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L237)

### `alternate-grid-walk`

From the grid origin with coin zero, all amplitudes agree with alternating horizontal and vertical Hadamard-coin shifts on the periodic grid for k rounds. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L257)

### `staggered-cycle-walk`

From vertex zero, all amplitudes agree with k rounds of π/2 Y rotations on the two alternating pairings of adjacent cycle vertices. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L265)

### `szegedy-walk`

Row and column providers prepare equal weights on a label and its low-bit flip. The full edge state matches k pairs of row and column reflections for this transition rule. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L309)

### `mnrs-walk-search`

With uniform position preparation, a reflection about that state as the walk provider, and a single marked vertex, all amplitudes match k mark-and-reflect steps with both extra registers zero. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L323)

### `johnson-coined-walk`

Start with the lowest floor(n/2) positions occupied and a uniform coin over index pairs. All amplitudes match k rounds of coin diffusion and conditional bit transposition. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L282)

### `skw-search`

For the all-ones marked hypercube vertex, the full state agrees with the reference marked coin and directional shift for k steps, with the XOR mark flag cleared. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L339)

### `akr-grid-search`

On the periodic grid with its last site marked, all position, coin and mark amplitudes match k marked-coin steps with the flip-flop shift and a cleared flag. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L354)

### `tulsi-grid-search`

On the same single-mark periodic grid, the complete state matches the reference ancilla rotations, controlled marked reflection and controlled grid walk for k steps, including the cleared mark register. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L366)

### `complete-graph-walk`

From ordered edge (0,0), every edge amplitude agrees with k rounds of reflection about the column mean followed by exchange of the two vertex registers. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L288)

### `continuous-cycle-walk`

From the origin at time k/8, the full state equals the inverse discrete Fourier transform of the phases from the cycle eigenvalues 2 cos(2πj/N). [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L373)

### `continuous-hypercube-walk`

From the origin at time t = k/8, every vertex of weight w has amplitude cos(t)^(n−w) times (−i sin(t))^w. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/queries.py#L376)


## Arithmetic and transforms

### `quantum-fourier-transform`

For every basis input a, all complex amplitudes equal the positive-sign Fourier column indexed by a XOR (k mod N). [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L45)

### `haar-wavelet-transform`

For every basis input a, the full output equals the Haar scaling coefficient and signed detail coefficients at each level for the point a XOR (k mod N). [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L53)

### `draper-adder`

For every pair (a,b), the basis output has amplitude one at (x,(x+b) mod N), where x = a XOR (k mod N). [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L65)

### `cuccaro-adder`

For every pair (a,b), the basis output has amplitude one at (x,(x+b) mod N,0), including the cleared carry, with x = a XOR (k mod N). [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L65)

### `schoolbook-multiply-accumulate`

For every pair (a,b) with accumulator initially 1, the output is (x,b,(1+xb) mod N²), where x = a XOR (k mod N). [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L70)

### `binary-polynomial-multiply`

For every pair (a,b), the inputs emerge as x = a XOR (k mod N) and b. The product is the carryless polynomial product formed by XOR of shifted copies of x. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L77)

### `hamming-weight`

For every basis input a, the output is (x, popcount(x)), with x = a XOR (k mod N) and a zero-initialized count register. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L55)

### `unsigned-comparison`

For every input pair (a,b), the output preserves x = a XOR (k mod N) and b, and returns exactly the bit for x < b. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L68)

### `reversible-insertion-sort`

For all 27 triples drawn from 0, N/2 and N−1, the test compensates for the builder's XOR mask and checks unit probability on the sorted packed keys, summing over the history register. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L80)

### `restoring-division`

For every dividend a and divisor d = 1 + (k mod (N−1)), the two output registers give the remainder and integer quotient of a divided by d. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L58)

### `odd-constant-multiplication`

Every basis input a maps with amplitude one to (2k+1)a modulo N. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L56)

### `linear-feedback-shift-register`

For every starting word, the final basis value equals k iterations of a classical right shift with the feedback bit computed as the parity under tap mask (1 OR (2k)). [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L63)


## State preparation

### `cat-state-preparation`

From zero, the amplitudes at zero and the all-ones word are 1/√2 and exp(iπ/k)/√2, respectively. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L102)

### `dicke-state-preparation`

The full state has equal positive amplitudes at every word of weight 1 + ((k−1) mod n) and zero amplitude elsewhere. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L106)

### `grover-rudolph-loading`

All amplitudes equal the positive square roots of the normalized masses 2x+1+2k for the catalogue's discrete distribution. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L110)

### `bayesian-network-qsample`

Each output amplitude equals the square root of the joint probability obtained by multiplying the builder's specified conditional probabilities with up to two preceding bits as parents. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L123)

### `slater-determinant-preparation`

Starting with ceil(n/2) occupied orbitals, the full Fock-space vector equals the minors of the one-particle orbitals after the prescribed adjacent rotations. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L126)

### `graph-state-preparation`

Every word has amplitude of magnitude 1/√N. Its sign equals the parity of the occupied edges of the specified graph. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L124)

### `thermofield-double`

For each matched pair (x,x), the amplitude equals the square root of the specified product probability, with bit-i occupation probability 1/(1+(k+1)(i+1)). [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L131)

### `coherent-ising-gibbs`

The full state equals the positive square roots of the chain probabilities with equal initial-bit weights and a factor 1/(k+2) for each domain wall. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L125)

### `amplitude-transduction`

For each label x the amplitude with flag one equals sin(πx/(2kN))/√N. The assertion targets that flag branch. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L140)

### `unary-amplitude-loading`

At each one-hot word i, the amplitude is the positive square root of its normalized weight. Site i has weight k+i. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L141)

### `quantum-read-only-memory`

For every address x with the word initialized to 1, the output preserves x and returns 1 XOR ((x²+k) mod N). [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L145)

### `hidden-markov-sampling`

For every reported hidden and observed pair, the amplitude agrees with the square root of the joint probability from the hidden chain and independent per-bit emissions, with flip rate 1/(k+3). [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L149)


## Hamiltonian simulation

### `ising-product-formula`

From basis label 1, the full state matches k ordered product-formula steps with nearest-neighbour ZZ rotations of angle 2/k and single-site X rotations of angle 1/k. The reference is the discrete product. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L190)

### `heisenberg-strang`

From basis label 1, amplitudes match k symmetric sweeps through the bond XX, YY and ZZ terms in forward and reverse order, each with rotation angle 1/k. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L191)

### `hubbard-jordan-wigner`

Starting with one fermion on the first orbital, amplitudes on the same-spin sites agree with the single-particle hopping recurrence after k sweeps. This input leaves the onsite interaction inactive. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L224)

### `split-operator-schrodinger`

From basis label 1, the complete vector matches k split steps, each with two position half-phases and a momentum phase evaluated with a discrete Fourier transform. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L198)

### `toric-code-evolution`

From the zero state on the periodic lattice, the amplitudes in the expected star-flip expansion agree with the commuting star rotations and the phase of the initial plaquette sector. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L263)

### `qdrift`

From basis label 1, all amplitudes match the product of k sampled Pauli rotations reconstructed from the fixed seed. This probes one realization per setting. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L204)

### `imaginary-time-filter`

For every label x with w domain walls, the unnormalized amplitude in the flag-zero branch equals 1/√(N(k+1)^w). [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L205)

### `density-matrix-exponentiation`

The system and all k copies begin in basis state 1. The amplitude of this joint state with workspace zero equals exp(−i), testing the partial swaps on a common SWAP eigenstate. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L211)

### `fermionic-swap-network`

From basis word 3, total probability in the two-particle sector equals one. The comparison sums over configurations and phases within that sector. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L227)

### `quantum-kicked-top`

From basis label 1, all amplitudes match k dense reference cycles of π/2 site-Y rotations followed by ZZ rotations of angle 1/n on every pair. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L236)

### `digitized-quantum-annealing`

From the prepared uniform state the amplitudes match the k-step midpoint schedule for transverse fields, chain bonds and a site-Z field. The reference predicts the digitized evolution. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L245)


## Variational algorithms

### `maxcut-qaoa`

The full state matches alternating ZZ cost and X mixer layers on the unit-weight chain. A separate four-vertex graph with edge weights 1/2 and −2/3 and two angle pairs matches all 16 reference amplitudes. The linked Qatlib edge-derivative bound concerns a scalar expression. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L319) · [Weighted graph check](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/test_catalogue.py#L42)

### `independent-set-alternating-operator`

From zero, total probability on independent sets of the path is one and the zero-word amplitude magnitude falls below 1 − 10⁻⁶. This checks feasibility and departure from the initial state. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L325)

### `balanced-bisection-xy-qaoa`

Starting from a word of weight floor(n/2), every amplitude agrees with the reference ZZ cost and nearest-neighbour XX and YY mixer rotations for k layers. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L320)

### `variational-eigensolver-shot`

From zero, all amplitudes match the prescribed trial preparation followed by the selected readout basis (X for even k and Z for odd k). The check covers a single measurement setting. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L333)

### `unitary-coupled-cluster-singles`

From n occupied orbitals among 2n modes, all amplitudes agree with Slater determinants of the orbitals obtained from the prescribed occupied-to-virtual single-excitation rotations. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L335)

### `quantum-kernel-estimation`

The complex amplitude of output zero equals the inner product between the independently prepared feature states at samples k+1 and k, in that order. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L347)

### `data-reuploading-classifier`

For the fixed features and angle schedule, all amplitudes match k layers of Z and Y rotations and controlled-Z entanglers. The observable tested is the circuit state. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L322)

### `quantum-convolutional-network`

From the all-ones input, all joint label and feature amplitudes match a dense reference for the successive convolution and conditional pooling steps, including retired wires. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L370)

### `quantum-autoencoder`

From zero, the joint latent and remaining-register vector, in the declared wire order, matches the k-layer trial circuit. The comparison covers the encoder state. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L334)

### `quantum-circuit-born-machine`

From zero, all amplitudes match the fixed k-layer product of site-Y and nearest-neighbour XX rotations, prior to any parameter training. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L321)

### `quantum-geometric-tensor-shot`

The probe's parity expectation equals the real expectation of X on the first site times Z on the last site in the independently prepared trial state. One observable is checked. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L350)

### `parameter-shift-gradient`

Every joint amplitude at each data label and shift flag matches the corresponding trial state with first-site angle displaced by +π/2 or −π/2, scaled by 1/√2. This checks the two branches before classical differencing. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L352)


## Spectral algorithms and block encodings

### `jordan-gradient-estimation`

The two packed gradient components are deterministic. The x component gives k mod N and y gives (2k+1) mod N for the implemented linear phase. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L384)

### `hhl-grid-linear-solver`

With RHS basis label 1 and a scalar evolution at grid label 2, the amplitudes with cleared phase register are 1/2 for success flag one and √3/2 for flag zero. This checks one eigenvalue and input vector. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L387)

### `quantum-signal-processing`

Both amplitudes from zero match the initial Z rotation and k alternating X and Z rotations evaluated as two-dimensional matrix products for the fixed angle schedule. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L393)

### `singular-value-transformation`

Bind a unit-scale block with a 0.7-radian signal-Y rotation. Both signal amplitudes at system label zero match the alternating signed rotations and phase factors of the reference schedule. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L397)

### `linear-combination-of-unitaries`

With low-bit X and Z as providers and zero input, the signal-zero amplitudes at data labels 0 and 1 equal 1/(k+1) and k/(k+1), respectively. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L408)

### `hamiltonian-qubitization`

The full joint vector from zero equals the first column of the kth power of the dense reference walk built from low-bit X, all-site Z parity, and a signal reflection. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L425)

### `rodeo-eigenstate-filter`

For a scalar time step of phase π/4 on zero input, the joint amplitude at data zero and all record bits zero is one. This is a matched-phase case. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L420)

### `circulant-block-encoding`

From the last position, the signal-zero amplitudes at that position and at the wrapped position zero equal 1/(k+1) and k/(k+1), respectively. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L411)

### `truncated-taylor-simulation`

With a low-bit X involution and zero input, the two signal-zero amplitudes at labels 0 and 1 are proportional to 1−1/(2k²) and −i/k, divided by their summed magnitudes. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L415)


## Measurement and sampling

### `local-pauli-shadows`

From the all-ones word, the full premeasurement vector matches the product of local basis rotations chosen by the seeded setting. The comparison covers this shot circuit. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L437)

### `choi-process-tomography`

For a low-bit X process, every joint reference-output amplitude agrees with the analytic Choi vector rotated into the local measurement bases chosen by k. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L445)

### `bell-difference-sampling`

With both copies prepared by a low-bit X gate, the reported difference marginal is uniform on N labels. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L449)

### `virtual-distillation`

For k+1 identical copies of basis label 1, the copies stay at their initial labels and the output probe is one with joint amplitude one. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L455)

### `hahn-spin-echo`

With site-dependent phase detunings of 0.1(i+1) radians, the final zero-state amplitude has magnitude one. This checks refocusing up to a global phase. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L459)

### `randomized-mirror-benchmark`

The ideal seeded mirror circuit returns the all-ones input with amplitude one. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L461)

### `cross-entropy-benchmark`

From zero, the complete state matches an independent dense evaluation of the seeded k-cycle circuit. The quantity checked is the ideal state prior to sampling. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L474)

### `iqp-sampling`

The complete vector equals the Hadamard transform of the reference phases from the seeded linear coefficients and prescribed adjacent quadratic and cubic terms. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L485)

### `ghz-phase-interferometry`

The probability of the all-zero word equals cos²(nkπ/(2(2n+1))) at the catalogue phase setting. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/families.py#L486)


## Communication and error correction

### `quantum-teleportation`

A Hadamard and a π/2 phase on the low payload bit prepare a coherent input based on label N−2. After undoing that preparation on Bob, his marginal returns N−2 and each of the two sender marginals is uniform. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/protocols.py#L64)

### `superdense-coding`

For the packed message with high half N−2 and low half 1, the receiver's complete decoded-message marginal is concentrated on that message. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/protocols.py#L71)

### `entanglement-swapping`

From zero the simulator reports N³ joint labels. In each, the outer labels agree and the amplitude is positive with magnitude 1/√(N³). [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/protocols.py#L73)

### `bbpssw-distillation`

With a clean Bell source and a phase-flipped Bell pair in each test round, the syndrome record is uniform over matched bit pairs. For every accepted record the retained 00 and 11 amplitudes differ by the factor (−1)^k. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/protocols.py#L112)

### `dejmps-distillation`

A phase-flipped test Bell pair gives zero probability of all rounds passing and unit probability of disagreement in the first pair. Clean pairs give uniform matched records and equal retained 00 and 11 amplitudes for each accepted record. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/protocols.py#L116)

### `ghz-secret-sharing`

For secret bit one, the n+1 shares have a uniform distribution over odd-parity words and zero weight on even-parity words. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/protocols.py#L79)

### `bb84`

On an identity channel, key N−2 and bases differing only on the low bit give equal probability to the key and to its low-bit flip at the receiver. The checked quantity is the receiver marginal. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/protocols.py#L87)

### `bbm92`

On an identity channel with the same all-ones basis mask at both ends, the joint marginal is uniform on equal Alice/Bob strings. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/protocols.py#L90)

### `ghz-mermin-test`

The three outcomes are uniform over four bit strings of the selected parity, even if k is divisible by four, odd otherwise. Both swept values select odd parity. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/protocols.py#L82)

### `quantum-one-time-pad`

With X key 1, Z key zero, a Hadamard channel on the low bit and a final Hadamard test rotation, the message marginal is concentrated on label 1. This exercises the selected keyed circuit. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/protocols.py#L94)

### `repetition-error-correction`

Test no fault and an X fault at each of three positions, repeated at the same position across k rounds. For two coherent payload probes, inverse preparation recovers zero, the work block clears and the syndrome records the expected location every round. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/protocols.py#L133)

### `shor-error-correction`

Test no fault and X, Z or combined XZ on every one of nine wires, with the same fault across k rounds. Two coherent probes recover the payload after inverse preparation, clear the work block and return the expected bit and phase syndromes. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/protocols.py#L134)

### `steane-error-correction`

Test no fault and X, Z or combined XZ at each of seven positions, repeated across k rounds. Two coherent probes recover the payload after inverse preparation, clear the work block and return the predicted parity-check columns in the two syndrome banks. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/protocols.py#L135)

### `four-qubit-error-detection`

Encode payload 3 in each of k blocks. For no fault and every single-site X, Z or combined XZ repeated across blocks, each two-bit syndrome identifies the fault type. Payload preservation is checked in the clean case. [Test](https://github.com/quantum-atlas-ai/OracqVerify/blob/7090429b791ab705525075388cd05eb095fd6359/tests/catalogue/protocols.py#L136)
