<div align="center">

# OracqVerify

**Lean 4 compositional proof kernel for open quantum programs, late oracle binding &amp; trustworthy FTQC compilation**

[![CI](https://github.com/quantum-atlas-ai/OracqVerify/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/quantum-atlas-ai/OracqVerify/actions/workflows/ci.yml?query=branch%3Amain)
[![Docs](https://github.com/quantum-atlas-ai/OracqVerify/actions/workflows/pages.yml/badge.svg?branch=main)](https://quantum-atlas-ai.github.io/OracqVerify/)
[![qatlib](https://img.shields.io/badge/qatlib-f82df80bc-17665b)](https://github.com/quantum-atlas-ai/qatlib/commit/f82df80bcac677572915dca54edd3a34ba1e28f2)
[![Companion](https://img.shields.io/badge/Language-OracQ%20(RIR)-1d4d85)](https://iai-ustc-quantum.github.io/oracq/)
[![arXiv](https://img.shields.io/badge/arXiv-2611.36277-b31b1b.svg)](https://arxiv.org/abs/2611.36277)
[![License: MIT](https://img.shields.io/badge/License-MIT-informational.svg)](LICENSE)

[**Documentation**](https://quantum-atlas-ai.github.io/OracqVerify/) &middot;
[**Getting Started**](docs/get-started.md) &middot;
[**Ecosystem &amp; Roadmap**](docs/ecosystem.md) &middot;
[**OracQ Docs ↗**](https://iai-ustc-quantum.github.io/oracq/) &middot;
[**112 Circuit Families**](docs/catalogue/families.md) &middot;
[**Paper (arXiv)**](https://arxiv.org/abs/2611.36277)

</div>

---

**Verify a quantum circuit before choosing its oracle.**

**OracqVerify** is a deterministic Lean&nbsp;4 verification kernel for programs in [**OracQ's**](https://iai-ustc-quantum.github.io/oracq/) register-level intermediate representation (RIR). An open algorithm specifies what it requires from each oracle slot—ordered register views, coherent control/adjoint capabilities, QRAM bank interfaces, and exact or approximate matrix contracts. OracqVerify's Lean linking theorems transfer the caller's proof to concrete bindings when the chosen implementations satisfy their public contracts and restore private workspace to zero, **without flattening loops or trusting the compiler, library, or AI search engine that produced the circuit.**

## Part of the Three-Layer Verified FTQC Stack

```text
┌────────────────────────────────────────────────────────────────────────────┐
│ 1. Qatlib (Lean 4)         Formal quantum mathematics & algorithm theorems │
│    https://github.com/quantum-atlas-ai/qatlib                              │
└────────────────────────────────────┬───────────────────────────────────────┘
                                     │ certified static export (112 families)
                                     ▼
┌────────────────────────────────────────────────────────────────────────────┐
│ 2. OracQ (Python / RIR)    Persistent open programs, scientific libraries, │
│    https://iai-ustc-quantum.github.io/oracq/                               │
│    typed QRAM, reversible math compiler & compositional resource ledgers   │
└────────────────────────────────────┬───────────────────────────────────────┘
                                     │ decoded open & bound RIR + snapshots
                                     ▼
┌────────────────────────────────────────────────────────────────────────────┐
│ 3. OracqVerify (Lean 4)    Zero-trust compositional proof kernel checking  │
│    https://quantum-atlas-ai.github.io/OracqVerify/                         │
│    phase-sensitive linking, clean workspace exit & quantitative bounds     │
└────────────────────────────────────────────────────────────────────────────┘
```

- **Phase-sensitive exact linking (`ScopedSourceLink`)**: checks ordered register slices, lexical QRAM bank forwarding, coherent `Control` relative phases, `Adjoint` reversal, and clean private workspace restoration.
- **Quantitative &amp; projected error bounds**: propagates operator-norm budgets compositionally (`ScopedLinkError`) and certifies weighted block-encoding replacement for SELECT/PREPARE callers such as LCHS (`WeightedBlockReplacement`).
- **112 static Qatlib circuit families**: `algorithm-circuits` exports parameterized circuits across nine quantum algorithm domains directly to Qatlib source JSON and OracQ RIR.

## Try the Verifier

Install [Elan](https://github.com/leanprover/elan) and run from the repository root (Lake automatically selects Lean 4.35.0 and the pinned public Qatlib revision):

```sh
lake exe @Qatlib/get_cache    # optional: fetch precompiled public Qatlib cache
lake build oracq-verify
verifier=.lake/build/bin/oracq-verify
theorem=OracqVerify.Generators.DeutschJozsa.generate_correct

"$verifier" generate "$theorem" 3 > dj.open.json
"$verifier" verify "$theorem" dj.open.json 3
```

A successful check prints `"verified":true` in `"open"` mode for a 3-bit Deutsch–Jozsa caller whose XOR oracle slot remains open. To walk through binding a single open Grover caller to both a controlled-Z gate provider and a QRAM provider with a clean private flag, see the [**Grover binding walkthrough**](docs/binding.md).

## Generate Static Circuits (112 Families)

The companion `algorithm-circuits` executable builds parameterized circuits from Lean definitions backed by public Qatlib across search, walks, reversible arithmetic, state preparation, Hamiltonian dynamics, variational circuits, spectral/block-encoding algorithms, measurement, and error correction:

```sh
lake build algorithm-circuits
cli=.lake/build/bin/algorithm-circuits
"$cli" list
"$cli" rir dicke-state-preparation 6 2 > dicke.rir.json
```

See the [**Circuit generation guide**](docs/catalogue/index.md), [**Family and module index**](docs/catalogue/families.md), and [**Checked specifications**](docs/catalogue/specifications.md).

## Verified Results &amp; Repository Layout

The public CI suite builds the Lean verifier, checks the pinned Qatlib badge against Lake's declaration/manifest/checkout, runs all theorem-backed generator and binding regressions, and validates **224 instances across 112 families** in OracQ (including a 128-wire Grover caller with 1,000,000 iterations encoded in a 77,394-byte compact RIR file). See [**Verification results**](docs/results.md) and [**CI runs**](https://github.com/quantum-atlas-ai/OracqVerify/actions/workflows/ci.yml).

| Directory | Contents |
| --- | --- |
| [OracqVerify/CLI](OracqVerify/CLI) | Verifier command handlers, dispatched by [Main.lean](Main.lean) |
| [OracqVerify/RIR](OracqVerify/RIR) | Register syntax, scoped semantics, exact &amp; quantitative linking theorems |
| [OracqVerify/Generators](OracqVerify/Generators) &amp; [Verification](OracqVerify/Verification) | Theorem-backed generators and concrete algorithm/error certificates |
| [OracqVerify/AlgorithmCircuits](OracqVerify/AlgorithmCircuits) | Executable Qatlib circuit builders across nine domains (112 families) |
| [tests/catalogue](tests/catalogue), [fixtures](fixtures) &amp; [scripts](scripts) | Catalogue reference tests, paper inputs, axiom audits &amp; reproduction scripts |

## Strategic Direction &amp; Ecosystem Roadmap

OracqVerify is evolving jointly with [**OracQ**](https://iai-ustc-quantum.github.io/oracq/) toward a **verifiable FTQC 2.0 compilation kernel**—graduating compiler translation validation for reversible arithmetic, adding module-encapsulated deterministic measurement-based uncomputation (MBU) with symbolic all-2^M phase tracking, extending quantitative linking with Stinespring tail bounds, and introducing narrow frontend adapters for external frameworks.

Read the [**Ecosystem &amp; Roadmap overview**](docs/ecosystem.md) and the full multi-horizon [**Strategic Roadmap on OracQ ↗**](https://iai-ustc-quantum.github.io/oracq/roadmap.html).

## Reproduce &amp; Audit

Install [uv](https://docs.astral.sh/uv/) with Python 3.11+ and run the full public suite:

```sh
bash scripts/check.sh
lake env lean scripts/audit_axioms.lean    # inspect transitive axiom dependencies
```

To preview or build the documentation site locally:

```sh
uv run --no-project --python 3.12 --with-requirements docs-requirements.txt mkdocs build --strict
```

See [**Paper and reproduction**](docs/research.md) and the [**Repository guide**](docs/repository.md) for adding new catalogue families or repeating the timing experiments.

## Citation

If you use OracqVerify or OracQ in your research, please cite:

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

@misc{chen2026oracq,
  title         = {oracq: A Modular Framework for Implementing and Analyzing
                   Quantum Scientific Computing Algorithms},
  author        = {Zhao-Yun Chen and Ming-Yang Tan and Guo-Ping Guo},
  year          = {2026},
  eprint        = {2610.41431},
  archivePrefix = {arXiv},
  primaryClass  = {quant-ph},
  url           = {https://arxiv.org/abs/2610.41431}
}
```

## License

OracqVerify is released under the [MIT License](LICENSE). Its dependencies retain their own licenses.
