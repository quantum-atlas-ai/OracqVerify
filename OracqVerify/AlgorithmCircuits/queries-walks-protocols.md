# Query, walk, and communication circuits

The catalogue uses `n` for the data or coordinate width unless specified below. Ports and multiwire controls use little-endian order. The entry starts with every unspecified port in zero. Set the input ports before execution and use the emitted terminal readout for sampling. All named slots support controlled and adjoint calls. The exporter rounds angles to twelve decimal places.

## Queries and phase readout

| Circuit | Slot contract and readout |
| --- | --- |
| `deutsch-jozsa` | `promise_phase` applies the sign of a constant or balanced Boolean function. Zero input readout denotes the constant case. |
| `bernstein-vazirani` | `linear_xor` XORs the parity function into a one-bit answer. The input readout is the parity mask and the answer returns to zero. |
| `simon` | `periodic_xor` XORs an `n`-bit function with a promised nonzero XOR period and exactly two preimages per output. Collect input samples and solve the homogeneous equations over GF(2). |
| `grover` | `marked_phase` negates exactly the marked basis states. `k` is the number of Grover iterations. Sample the search port. |
| `fixed-point-search` | `marked_xor` computes the mark into a one-bit answer by XOR. `k` is the pi/3 recursion depth. Sample the search port with the mark wire returned to zero. |
| `amplitude-amplification` | `prepare_amplitude` prepares a state with an explicit good subspace indicated by `success=1`. Sample that wire after `k` reflections about the prepared state and the good subspace. |
| `amplitude-estimation` and `quantum-counting` | The first uses `prepare_amplitude`. The second prepares a uniform search state and uses `counted_phase` to mark items. Decode sample `y` from the `k`-bit estimate as `sin²(π y / 2^k)`. For counting, multiply by the search space size. |
| `phase-estimation` | `evolution` applies the desired unitary to a prepared target eigenstate. The `k`-bit estimate divided by `2^k` gives its phase in turns. |
| `hadamard-test` and `dqc1-trace` | `overlap_unitary` acts on the supplied target state. `trace_unitary` acts on one half of a maximally entangled purification. The probe expectation gives the real component for odd `k` and the imaginary component for even `k`. |
| `swap-test` and `destructive-swap-test` | Supply two `n`-qubit states. Convert the controlled-swap probe probability to overlap squared using `2p(0)-1`. For Bell-pair readout, take the parity of the bitwise AND of the low and high halves of the result and average its sign. |
| `bent-hidden-shift` | Bind `shifted_bent_phase` to the sign of `f(x XOR s)` and `dual_bent_phase` to the sign of the Boolean Fourier dual of bent `f`. The width is the largest even value at most `n`. Sample the shift port. |
| `signed-forrelation` | Bind `first_phase` and `second_phase` to the signs of two Boolean functions. The mean probe sign estimates their signed two-function forrelation. |
| `cyclic-period-finding` | `cyclic_function_xor` adds the periodic output by bitwise XOR, with distinct outputs on distinct residues of the hidden period. Send the Fourier label samples to cyclic period recovery. |
| `quantum-order-finding` | The compiled bit permutation implements multiplication by two modulo `2^n-1` on valid residues and fixes the spare code. Recover the order from the `k`-bit estimate with repeated samples and classical rational reconstruction. |
| `abelian-discrete-log` | `multiply_generator` and `multiply_element` act on the same cyclic subgroup, whose identity is encoded as one. Split each Fourier sample into two `k`-bit labels and use their arithmetic relation for classical recovery. |
| `hidden-linear-function` | Samples a linear representative of the quadratic form whose off-diagonal terms are the binary path edges. The low `n` bits of `k` specify the diagonal terms. |

## Walks

The graph circuits use `k` walk steps. The continuous-time circuits use time `k/8`. The cycle Hamiltonian is diagonal in the Fourier basis with eigenvalues `2 cos(2πj/2^n)`. The hypercube Hamiltonian is the sum of the commuting single-coordinate Pauli X operators.

The coined hypercube uses `n` directions and the Johnson walk uses one direction for each unordered pair of membership indices. Their coin preparations give equal amplitudes to the valid directions and omit padded labels. The Johnson walk begins with a subset of size `floor(n/2)` and includes self-loops for equal occupancies. The complete-graph walk uses all `2^n` destinations, including self-loops. The grid walks use a square torus of side `2^n`. The packed position places the first coordinate in the low half.

`szegedy-walk` expects `prepare_transition_row` to prepare amplitudes `sqrt(P[i,j])` in the right register given `(i,0)`. Bind `prepare_transition_column` to the analogous column preparation given `(0,j)`, using the reverse transition probabilities. Each preparation must extend to a unitary on the two ports.

`mnrs-walk-search` expects `prepare_stationary_edge` to prepare the initial stationary state and `walk_step` to give that state eigenphase zero. A positive eigenphase gap in the reachable search space determines the fidelity of the stationary reflection at the supplied fixed `n`-bit phase resolution. `mark_vertex` is a phase oracle on the position port. [Search via Quantum Walk](https://www.liafa.univ-paris-diderot.fr/~santha/Papers/mnros11.pdf)

`skw-search` binds `mark_vertex_xor` on the hypercube. `akr-grid-search` and `tulsi-grid-search` bind `mark_site_xor` on the square torus. The three circuits compute and uncompute a one-bit predicate. The Tulsi ancilla starts at one and the marked reflection is rotated by an angle with `cos δ = 1/sqrt(2n)`. Sample the position and check the mark in the host. [AKR grid search](https://arxiv.org/abs/quant-ph/0402107) · [Tulsi controlled walk](https://arxiv.org/abs/0801.0497)

## Communication and error control

| Circuit | Ports, slots, and host use |
| --- | --- |
| `quantum-teleportation` | Supply the state in `payload` and read the transferred state at `bob`. Bell outcomes are retained in the first two registers and used as coherent correction controls. |
| `superdense-coding` | Place phase bits in the low half of `message` and bit-flip bits in its high half. `decoded` has the same order. |
| `entanglement-swapping` | The `relay` port holds both Bell outcomes. The corrections leave the left and right ports in Bell pairs independent of the relay record. |
| `bbpssw-distillation` and `dejmps-distillation` | `prepare_source_pair` and `prepare_test_pair` prepare one pair each, with Alice in the low bit. There are `k` fresh test pairs and the host keeps the source pair when every two-bit test outcome is 0 or 3. Prepare or twirl BBPSSW input ensembles in the host as needed. |
| `ghz-secret-sharing` | Supply a classical phase bit in `secret`. The `n+1` receivers recover it by XORing the `shares` readout. |
| `bb84` and `bbm92` | Supply classical basis strings using zero for Z and one for X. Bind `channel` to a unitary realization on the transmitted signal. The host sifts matching bases and runs its classical post-processing. For BBM92, Alice's outcomes occupy the low half. |
| `ghz-mermin-test` | `k mod 4` selects XXX, YYX, YXY, or XYY. Multiply the three measured signs to obtain the correlator sample. |
| `quantum-one-time-pad` | Supply classical `x_key` and `z_key` values. The transmitted `message` receives the pad before the call to `channel` and the inverse pad afterward. |
| `repetition-error-correction`, `shor-error-correction`, and `steane-error-correction` | Supply the state in `payload` and zero the remaining ports. Bind `pauli_noise` to a unitary on the physical block. Each of the `k` protected rounds corrects one X fault for repetition or one single-qubit Pauli fault for Shor and Steane. Each round gets fresh syndrome bits. |
| `four-qubit-error-detection` | Supply two logical qubits per block, packed into `payload` for `k` independent blocks. `pauli_noise` acts on the four physical qubits of each block. Postselect on zero syndrome per block. Within each two-bit syndrome the low bit measures ZZZZ and the high bit measures XXXX. |

Run the domain regressions with Oracq installed. Both scripts accept an existing export directory as a positional argument and the matching `--n` and `--k` values.

```sh
lake build algorithm-circuits
python OracqVerify/AlgorithmCircuits/test_queries.py --n 3 --k 3
python OracqVerify/AlgorithmCircuits/test_protocols.py --n 3 --k 3
```
