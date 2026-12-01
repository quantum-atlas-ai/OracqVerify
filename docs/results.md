# Verification results

The public CI run on 30 November 2026 built the Lean verifier, regenerated the Bell and Deutsch–Jozsa fixtures, and executed all **112 circuit families at two parameter settings**. A separate integration run checked the correspondence between the serialized Qatlib source and the submitted Oracq RIR for those 224 instances. These checks answer different questions about the same circuits. [Public CI run](https://github.com/quantum-atlas-ai/OracqVerify/actions/runs/46434673710) · [Verification model](verification.md)

## What the public suite reproduces

| Static parameters | RIR programs validated in Oracq | Families executed against reference cases |
| --- | ---: | ---: |
| `n=2, k=2` | 112 | 112 |
| `n=3, k=3` | 112 | 112 |

The catalogue spans nine domains. At the tested settings, 75 builders emit closed circuits and 37 declare external slots. The tests supply concrete providers for open circuits. Checks include complete small-adder input tables, Dicke-state amplitudes, Fourier readout distributions, and fault injection for the Shor and Steane codes. Each numerical result applies to the tested inputs. General algorithm guarantees appear as separate Lean theorems for the supported cases. [Specifications checked for each family](catalogue/specifications.md) · [Family, module and literature index](catalogue/families.md) · [Theorem-backed examples](research.md#open-bell-and-one-bit-deutschjozsa-fixtures)

For a scale check, the public runner emitted **128-wire Grover with 1,000,000 iterations** in a 77,394-byte RIR file. It checked the width and the single repeat instruction. Executing that open program would still require the marking oracle and its million logical calls. A four-vertex weighted MaxCut example also agreed with an independent amplitude calculation, including a nonlocal edge and a negative weight. [Scale and MaxCut checks](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/tests/catalogue/test_catalogue.py)

### Reproduce the catalogue measurements

From the repository root, run the following commands to retain both source and RIR JSON and print a summary. The reference runtime is pinned to the revision used in the acceptance run.

```sh
lake build algorithm-circuits
catalogue_oracq='oracq @ git+https://github.com/IAI-USTC-Quantum/oracq.git@c69f63eeb6c9e03e10eae51356c1e42e2c8d607c'
OPENBLAS_NUM_THREADS=1 uv run --no-project --with "$catalogue_oracq" --with 'numpy==2.2.6' \
  python -m tests.catalogue.test_catalogue --artifacts .lake/catalogue-results
```

The `validated` and `simulated` fields count families. The `translation_checks` field counts independent source-to-RIR checks and reads zero in the default public run. Supplying `--verifier PATH` selects an external executable that implements `verify-translation SOURCE RIR`. Run `bash scripts/check.sh` for the full public suite, including theorem-backed generators, binding and replacement checks. [Catalogue revision used for the measurements](https://github.com/quantum-atlas-ai/OracqVerify/tree/4c83ea8e112b0c29a1b1aa4d3ac362b63defd2a3) · [Qatlib revision](https://github.com/quantum-atlas-ai/qatlib/tree/f82df80bcac677572915dca54edd3a34ba1e28f2)

## Separate integration results

The companion verifier checked all 224 source/RIR pairs. Regeneration from a clean source tree reproduced the 448 files byte for byte. A separate seven-group acceptance run covered translation and binding, compact program size, the four-family baseline, the Simon host, QPE, LCHS, and reusable components. It generated 26 source artifacts. Reproducing these integration certificates requires the companion checker. The public repository provides the catalogue builders and Oracq reference tests.

### Retaining a loop and a shared module

A six-wire example called a shared module through ordered register views. Changing only the static repeat count increased the serialized RIR by one byte. Both artifacts retained one shared definition and one repeat node.

| Repetitions | Instructions after expansion | RIR bytes | Translation (s) | Check (s) |
| ---: | ---: | ---: | ---: | ---: |
| 7,500 | 15,002 | 2,020 | 2.92 | 2.98 |
| 75,000 | 150,002 | 2,021 | 2.92 | 2.94 |

These are individual process timings, including startup. The larger check used 72,712 KiB of peak memory. The counts measure representation and translation validation. Physical execution cost still depends on the expanded computation. [Public Qatlib composition example](https://github.com/quantum-atlas-ai/qatlib/blob/f82df80bcac677572915dca54edd3a34ba1e28f2/Qatlib/Concepts/CircuitExport/Composition.lean)

### Phase-estimation readout

For a normalized eigenstate and a unitary provider satisfying the slot contract, the QPE certificate bounds the total-variation distance to the ideal phase distribution by `p(p−1)/2 × 2×10⁻⁶` for `p` phase bits. The on-grid experiment used a Z provider on the one-qubit state `|1⟩`. The off-grid provider applied a phase of 0.375 radians.

| Phase bits | On-grid peak label | Measured off-grid distance | Proved upper bound |
| ---: | ---: | ---: | ---: |
| 2 | 2 | 2.04 × 10⁻⁸ | 2 × 10⁻⁶ |
| 3 | 4 | 7.69 × 10⁻⁸ | 6 × 10⁻⁶ |

The bound accounts for controlled rotations in the inverse Fourier transform. The measured distances compare the full terminal distributions of two concrete bindings. [Qatlib Fourier construction](https://github.com/quantum-atlas-ai/qatlib/blob/f82df80bcac677572915dca54edd3a34ba1e28f2/Qatlib/Concepts/CircuitExport/Fourier.lean)

### LCHS and Simon

For a 16-node LCHS grid at time `1/16`, the companion verifier checked the nine-bit selector, mixed branch implementations and both columns of the success block. With the certified normalization, the operator-norm error is at most **3/4 against continuous evolution** for the tested Hamiltonian. The paper’s four-node linked result gives **1/50 against its specified finite quadrature**. The baselines and reference operators differ. [Grid construction](https://github.com/quantum-atlas-ai/qatlib/blob/f82df80bcac677572915dca54edd3a34ba1e28f2/Qatlib/Concepts/CircuitExport/LchsGrid.lean) · [Paper results](research.md)

In the three-bit Simon case, the classical host recovered the hidden period 5 after three samples. Additional cases exercised exhausted sampling budgets and rejection of an invalid promise. The host decides whether to run the static circuit again after a terminal readout. [Simon source semantics](https://github.com/quantum-atlas-ai/qatlib/blob/f82df80bcac677572915dca54edd3a34ba1e28f2/Qatlib/Concepts/CircuitExport/Simon.lean)
