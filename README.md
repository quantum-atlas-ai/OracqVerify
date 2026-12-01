# OracqVerify

[![CI](https://github.com/quantum-atlas-ai/OracqVerify/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/quantum-atlas-ai/OracqVerify/actions/workflows/ci.yml?query=branch%3Amain)
[![qatlib](https://img.shields.io/badge/qatlib-f82df80bc-17665b)](https://github.com/quantum-atlas-ai/qatlib/commit/f82df80bcac677572915dca54edd3a34ba1e28f2)

**Verify a quantum circuit before choosing its oracle.** OracqVerify checks programs in Oracq’s register-level intermediate representation (RIR). An open circuit describes what it needs from an oracle. A Lean linking theorem carries the caller’s guarantee over to a concrete binding when the implementation satisfies that contract and restores its private workspace.

[Documentation](https://quantum-atlas-ai.github.io/OracqVerify/) · [Getting started](docs/get-started.md) · [Verified results](docs/results.md) · [Repository guide](docs/repository.md) · [Paper on arXiv](https://arxiv.org/abs/2611.36277)

## Try the verifier

Install [Elan](https://github.com/leanprover/elan) and run these commands from the repository root. Lake reads the pinned Lean toolchain and public Qatlib dependency.

```sh
lake build oracq-verify
verifier=.lake/build/bin/oracq-verify
theorem=OracqVerify.Generators.DeutschJozsa.generate_correct

"$verifier" generate "$theorem" 3 > dj.open.json
"$verifier" verify "$theorem" dj.open.json 3
```

A successful check returns `"verified":true` in `"open"` mode. This three-bit Deutsch–Jozsa caller still has an XOR-oracle slot. To see a concrete binding, follow the two-bit Grover example. The same caller finds the marked address with either a controlled-Z gate or two coherent QRAM reads. [Grover binding walkthrough](docs/binding.md)

## Generate static circuits

A second executable emits parameterized circuits as Qatlib source JSON or Oracq RIR. The 112 families cover search, walks, arithmetic, state preparation, dynamics, variational methods, spectral algorithms, measurement, and communication protocols.

```sh
lake build algorithm-circuits
cli=.lake/build/bin/algorithm-circuits
"$cli" list
"$cli" rir dicke-state-preparation 6 2 > dicke.rir.json
```

This example prepares six qubits with exactly two excitations. The guide shows how to simulate it, bind external slots, supply a weighted MaxCut graph, or export the whole catalogue. [Circuit generation guide](docs/catalogue/index.md) · [Tested inputs and properties for all 112 families](docs/catalogue/specifications.md)

## Continuous integration

Every push to `main` and every pull request targeting it runs the Lean build and `scripts/check.sh` on Linux. CI checks the Open Bell and Deutsch–Jozsa fixtures against their exporters, runs the verifier regressions and exercises all 112 catalogue families. The Qatlib badge links to the exact upstream commit used for these checks. CI compares the badge with the Lake dependency declaration, manifest and actual checkout. [CI runs](https://github.com/quantum-atlas-ai/OracqVerify/actions/workflows/ci.yml)

## Results and source layout

The public suite validated and simulated 224 instances across nine domains. A 128-wire Grover caller with one million iterations occupied 77,394 bytes of RIR. The results page gives the exact inputs, the separate source-translation measurements, and the reference operators for the QPE and LCHS error bounds. [Verification results](docs/results.md)

| Directory | Contents |
| --- | --- |
| [OracqVerify/CLI](OracqVerify/CLI) | Verifier command handlers, dispatched by [Main.lean](Main.lean) |
| [OracqVerify/RIR](OracqVerify/RIR) | Register syntax, semantics and linking |
| [OracqVerify/Generators](OracqVerify/Generators) and [Verification](OracqVerify/Verification) | Theorem-backed generators and case-specific certificates |
| [OracqVerify/AlgorithmCircuits](OracqVerify/AlgorithmCircuits) | Executable Qatlib circuit builders, grouped by domain |
| [tests/catalogue](tests/catalogue), [fixtures](fixtures) and [scripts](scripts) | Catalogue reference tests, paper inputs and reproduction commands |

## Reproduce the results

Install [uv](https://docs.astral.sh/uv/) with Python 3.11 or newer, then run `bash scripts/check.sh`. The suite regenerates fixtures, builds the Lean targets, exercises alternative bindings, and checks the catalogue against small-instance references. The paper guide maps each experiment to its script and explains how to audit the proofs. [Reproduction and citation](docs/research.md)

The accompanying paper is *Verifying Quantum Programs Before Oracle Binding* by Zhao-Yun Chen, Ming-Yang Tan, Hao Pan, Yu Zhang, and Guo-Ping Guo. [arXiv:2611.36277](https://arxiv.org/abs/2611.36277)

To add a family or preview the documentation, follow the [repository guide](docs/repository.md).

OracqVerify is released under the MIT license. Its dependencies retain their own licenses. [License](LICENSE)
