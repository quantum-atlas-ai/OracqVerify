# Paper and reproduction

*Verifying Quantum Programs Before Oracle Binding* develops the linking theorem implemented by OracqVerify. Zhao-Yun Chen, Ming-Yang Tan, Hao Pan, Yu Zhang, and Guo-Ping Guo submitted the preprint on 26 November 2026. [Read the paper](https://arxiv.org/abs/2611.36277) · [Download the PDF](https://arxiv.org/pdf/2611.36277)

The [verification results](results.md) record the subsequent static-circuit experiments and their reproduction conditions.

## Run the experiments

From the repository root, run `bash scripts/check.sh`. It builds the Lean targets, regenerates fixtures, checks accepted and rejected bindings, and runs the algorithm catalogue regressions.

| Experiment | Reproduction script |
| --- | --- |
| Deutsch–Jozsa generation, binding, and readout | [check_generated.py](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/scripts/check_generated.py) |
| Grover with gate and QRAM implementations | [check_grover.py](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/scripts/check_grover.py) |
| Wider Grover search and LCHS instances | [check_wide_cases.py](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/scripts/check_wide_cases.py) |
| Controlled approximate phase binding | [check_approximate_phase.py](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/scripts/check_approximate_phase.py) |
| Sparse blocks, LCHS replacements, and amplitude amplification | [check_replacements.py](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/scripts/check_replacements.py) |
| LCHS selector and binding semantics | [check_lchs_semantics.py](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/scripts/check_lchs_semantics.py) |
| Named RIR and supported OriginIR-ext translations | [check_translation.py](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/scripts/check_translation.py) |

For the fixed LCHS caller, the linking result bounds operator-norm error by `1/50` relative to the specified **finite quadrature**. This reference matters when interpreting the reported bound.

## Open Bell and one-bit Deutsch–Jozsa fixtures

CI regenerates the serialized programs and their resource ledgers, then builds the Lean proofs over the decoded fixtures. Each bound example uses two logical qubits, zero T gates and zero QRAM queries.

| Bound fixture | Verified output on zero input | Strict gates |
| --- | --- | --- |
| Open Bell with controlled-X | Equal positive amplitudes on `00` and `11` | 3 H, 1 CZ |
| Deutsch–Jozsa with a constant-zero function | Input register reads 0 | 3 H, 1 X |
| Deutsch–Jozsa with the identity function | Input register reads 1 | 5 H, 1 X, 1 CZ |

The Bell proof counts two matrix instructions in Qatlib’s query word. The strict ledger expands controlled-X into H, CZ and H. Both Deutsch–Jozsa bindings call the Boolean slot once. [Bell proof](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/OracqVerify/OpenBellQatlib.lean) · [Deutsch–Jozsa proof](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/OracqVerify/DeutschJozsa.lean)

## Inspect proof dependencies

```sh
lake env lean scripts/audit_axioms.lean
```

The audit lists dependencies of the linking, generation, and case-study proofs. Its last two entries are native decisions used by the fixed nine-wire standalone LCHS arithmetic check. [Axiom audit](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/scripts/audit_axioms.lean)

## Repeat the timing workloads

```sh
oracq_requirement='oracq @ git+https://github.com/IAI-USTC-Quantum/oracq.git@3dbd194f0cae2217d41112123db2aadb74a44caf'
uv run --no-project --with "$oracq_requirement" python scripts/bench_verification.py --paper --repetitions 3
uv run --no-project --with "$oracq_requirement" python scripts/bench_verification.py --scoped --repetitions 3
```

Scoped timings use Linux `prlimit`. For the paper’s CPU-affinity protocol, pin each batch to one logical CPU. The public executable loads fewer dependencies at startup than the development executable used in the reported timings.

## Cite the paper

```bibtex
@misc{chen2026verifying,
  title         = {Verifying Quantum Programs Before Oracle Binding},
  author        = {Zhao-Yun Chen and Ming-Yang Tan and Hao Pan and Yu Zhang and Guo-Ping Guo},
  year          = {2026},
  eprint        = {2611.36277},
  archivePrefix = {arXiv},
  primaryClass  = {quant-ph},
  url           = {https://arxiv.org/abs/2611.36277}
}
```
