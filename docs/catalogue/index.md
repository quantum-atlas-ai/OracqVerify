# Static quantum algorithm circuits

The catalogue has 112 named Lean builders. Each takes a static problem size and parameters and produces a public Qatlib circuit with ordered ports, a terminal readout, and any external operation signatures. Determining the gate sequence requires no measurement results. The same Qatlib term supplies both the source JSON and the Oracq RIR. [Lean catalogue](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/OracqVerify/AlgorithmCircuits/Catalog.lean) · [Pinned public Qatlib](https://github.com/quantum-atlas-ai/qatlib/tree/f82df80bcac677572915dca54edd3a34ba1e28f2)

Browse the searchable family index to find a command-line identifier and its readout task. [Tested inputs and properties by family](specifications.md) · [Family and module index](families.md) · [Circuit literature](references.md)

## Generate and run

Run from the repository root. The commands emit JSON on standard output, except for batch export, which writes a source/RIR pair per algorithm. The slug used on the command line maps to an RIR entry with underscores. Use a separate output directory per parameter set.

```sh
lake build algorithm-circuits
cli=.lake/build/bin/algorithm-circuits
"$cli" list
"$cli" source dicke-state-preparation 6 2 > dicke.source.json
"$cli" rir dicke-state-preparation 6 2 > dicke.rir.json
"$cli" batch 2 2 .lake/catalogue-2-2
```

For the Dicke example, measuring the six data wires gives one of the 15 strings of weight two with equal probability, up to angle rounding. Save the following as `sample_dicke.py` in the same directory as the generated RIR.

```python
from pathlib import Path
from oracq import loads, simulate

program = loads(Path("dicke.rir.json").read_text())
result = simulate(program).amplitudes
probabilities = {label: abs(a)**2 for (label,), a in result.items() if abs(a) > 1e-9}
assert len(probabilities) == 15
assert all(label.bit_count() == 2 for label in probabilities)
```

Run the example with the catalogue’s pinned Oracq revision.

```sh
catalogue_oracq='oracq @ git+https://github.com/IAI-USTC-Quantum/oracq.git@c69f63eeb6c9e03e10eae51356c1e42e2c8d607c'
uv run --no-project --with "$catalogue_oracq" python sample_dicke.py
```

The two-integer entry point accepts `n >= 2` and `k >= 1`. The `list` command describes each task. Depending on the family, `n` determines register width, the number of sites, or the signal angle. The second parameter can specify rounds, precision, a seed, occupation, or a measurement setting. Some problems have a fixed intrinsic block size and vary their number of blocks or rounds. The register layout in each source artifact is authoritative. The first declared wire in a view has weight one.

| Domain | Families | Representative circuits |
| --- | ---: | --- |
| Queries and estimation | 19 | Simon sampling, fixed-point search, counting, abelian discrete-log sampling |
| Walks | 14 | Szegedy, Johnson, hypercube, AKR and Tulsi search |
| Reversible arithmetic and transforms | 12 | Draper and Cuccaro addition, division, convolution over F2, Haar transform |
| State preparation and loading | 12 | Dicke states, Grover–Rudolph, Slater determinants, coherent Markov paths |
| Hamiltonian simulation | 11 | Hubbard hopping, Heisenberg Strang splitting, qDRIFT, density matrix exponentiation |
| Variational circuits | 12 | MaxCut, feasible independent-set mixing, coupled-cluster singles, parameter shift |
| Spectral algorithms and block encodings | 9 | Grid HHL, Jordan gradient, qubitization, QSP, singular-value transformation |
| Measurement and sampling | 9 | Choi tomography, classical shadows, Bell-difference sampling, IQP |
| Communication and error correction | 14 | Teleportation, entanglement distillation, Shor and Steane recovery |

Separate entries can implement different algorithms for the same mathematical task. A variational energy shot, tomography setting, or error-detection protocol contributes its static quantum part. Classical optimizers, repeated experimental sampling, postselection, and decoding belong to the caller. Query promises and instructions for interpreting the readouts are given in the domain notes. [Queries, walks and protocols](contracts.md)

## Supply a problem instance

MaxCut also accepts a weighted graph and a layer schedule. Vertices are numbered from zero. Edge weights and angles in radians use an integer numerator and positive integer denominator. This example uses a nonlocal edge and a negative weight. Duplicate edges contribute additively.

```json
{
  "vertices": 4,
  "edges": [
    {"u": 0, "v": 3, "weight": {"num": 1, "den": 2}},
    {"u": 1, "v": 3, "weight": {"num": -2, "den": 3}}
  ],
  "layers": [
    {"gamma": {"num": 1, "den": 3}, "beta": {"num": -3, "den": 4}}
  ]
}
```

Save the object as `graph.json` and run `.lake/build/bin/algorithm-circuits rir maxcut-qaoa graph.json`. On a sampled string, sum the weights of edges with different endpoint bits. Each layer implements the weighted ZZ cost up to a common phase, followed by the X mixer. [Weighted graph builder](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/OracqVerify/AlgorithmCircuits/Variational.lean) · [QAOA](https://arxiv.org/abs/1411.4028)

## Inputs and interpretation

- The Python reference runtime initializes unspecified ports to zero. Arithmetic functions generally accept computational-basis or superposed operands. The catalogue summaries identify preparations such as an XOR offset by `k`. A register named `carry`, `syndrome`, `flags`, or `history` ordinarily starts at zero. Cuccaro's adder restores its carry ancilla. The sorting network intentionally retains comparison flags for reversibility. [Arithmetic builders](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/OracqVerify/AlgorithmCircuits/Arithmetic.lean) · [Cuccaro et al.](https://arxiv.org/abs/quant-ph/0410184)
- Open programs declare external slots. Bind each slot using its emitted name, ordered ports, contract, and control/adjoint capabilities before simulation. The contract label describes a promise. For example, HHL expects a supplied RHS and evolution with eigenphases `j/2^(k+1)` for positive grid indices `j`. Measuring success one weights each eigencomponent by `1/j`. The singular-value circuit uses the zero-signal block and the emitted phase schedule. [Spectral builders](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/OracqVerify/AlgorithmCircuits/Spectral.lean) · [HHL](https://arxiv.org/abs/0811.3171) · [Singular-value transformation](https://arxiv.org/abs/1806.01838)
- Jordan packs both gradients into one outcome with x in its low half. Choi tomography packs the reference in the low half and process output in the high half. Parameter shift places its shift label above the data bits. For a diagonal observable on the data, half the mean at label one minus half the mean at label zero gives the gradient. Density matrix exponentiation and virtual distillation expect independent copies of the input state. Conditional blocks and readout flags remain in the emitted circuit. [Measurement builders](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/OracqVerify/AlgorithmCircuits/Experiments.lean)
- The exporter quantizes primitive angles to the nearest multiple of `10^-12` radians. Some preparation angles are computed with host floating point before quantization. JSON source rationals and emitted RIR decimals describe the resulting gate angles exactly. The total algorithm error also depends on the preparation method, simulation time slices, or spectral promises. [State preparation](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/OracqVerify/AlgorithmCircuits/Preparation.lean) · [Grover–Rudolph](https://arxiv.org/abs/quant-ph/0208112) · [Dynamics](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/OracqVerify/AlgorithmCircuits/Dynamics.lean) · [qDRIFT](https://arxiv.org/abs/1811.08017)

## Reproduce acceptance

```sh
lake build algorithm-circuits
oracq_requirement='oracq @ git+https://github.com/IAI-USTC-Quantum/oracq.git@c69f63eeb6c9e03e10eae51356c1e42e2c8d607c'
OPENBLAS_NUM_THREADS=1 uv run --no-project --with "$oracq_requirement" --with 'numpy==2.2.6' \
  python -m tests.catalogue.test_catalogue
```

The runner generates all families at `(2,2)` and `(3,3)`, validates every RIR in Oracq, binds open slots to test implementations, and executes numerical or basis-state checks. The checks include analytic amplitudes, exhaustive small adders, support and conservation laws, fault recovery, and independent dense-matrix products. Each test checks the stated observable on its sampled inputs. The suite also exercises invalid inputs and an independently specified weighted graph. Pass `--artifacts DIRECTORY` to retain the JSON, and optionally `--verifier PATH` for an installed verifier exposing `verify-translation SOURCE RIR`.

The [results page](../results.md) records the measured values and how the optional translation check was run.

The scale probe emits a 128-wire Grover search with a million iterations in a single RIR repeat. That checks generation and compact structure. State-vector simulation has exponential memory requirements in the general case. Builders that explicitly enumerate a truth table, reachable prefixes, or reciprocal eigenvalues also have exponential generation cost in the corresponding address or precision width. Balanced Qatlib sequence trees limit the source nesting depth of long straight-line circuits. [Elaboration](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/OracqVerify/AlgorithmCircuits/Core.lean) · [Acceptance runner](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/tests/catalogue/test_catalogue.py)
