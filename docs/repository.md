# Repository guide

OracqVerify builds two executables. Use `oracq-verify` to reconstruct a submitted program and check its binding or a registered theorem. Use `algorithm-circuits` to instantiate a static family and export source or RIR. Both read the toolchain and dependency versions pinned at the repository root.

| Task | Start here |
| --- | --- |
| Trace a verifier command | [Main.lean](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/Main.lean) dispatches commands. [CLI/Programs.lean](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/OracqVerify/CLI/Programs.lean) handles resolution, translation and linking. [CLI/CaseStudies.lean](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/OracqVerify/CLI/CaseStudies.lean) invokes the case-specific certificates. |
| Inspect the meaning of RIR | Start with [Syntax](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/OracqVerify/RIR/Syntax.lean), [scoped resolution](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/OracqVerify/RIR/ScopedResolve.lean) and [scoped semantics](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/OracqVerify/RIR/ScopedSemantics.lean). [ScopedSourceLink](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/OracqVerify/RIR/ScopedSourceLink.lean) connects the decoded caller and binding. |
| Find a theorem-backed generator or certificate | [Generators/Registry.lean](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/OracqVerify/Generators/Registry.lean) associates theorem names with generators and checkers. [Verification](https://github.com/quantum-atlas-ai/OracqVerify/tree/main/OracqVerify/Verification) contains the concrete case proofs. |
| Find the builder for a catalogue family | [AlgorithmCircuits/Catalog.lean](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/OracqVerify/AlgorithmCircuits/Catalog.lean) assembles the nine domain modules. [Core](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/OracqVerify/AlgorithmCircuits/Core.lean) elaborates their designs into Qatlib terms. [Rir](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/OracqVerify/AlgorithmCircuits/Rir.lean) lowers the same terms into Oracq RIR. The [family index](catalogue/families.md) links directly to each definition. |
| Inspect inputs and run a regression | [fixtures/](https://github.com/quantum-atlas-ai/OracqVerify/tree/main/fixtures) holds serialized paper examples and resource ledgers. [scripts/check.sh](https://github.com/quantum-atlas-ai/OracqVerify/blob/main/scripts/check.sh) runs the public suite. [tests/catalogue/](https://github.com/quantum-atlas-ai/OracqVerify/tree/main/tests/catalogue) holds the reference calculations, providers and acceptance runner for the catalogue. |
| Look up measured guarantees | [Verification results](results.md) gives parameter sets, reference quantities and commands. [Paper and reproduction](research.md) lists the original case studies and timing scripts. |

## Update a catalogue family

1. Edit the builder in its Lean domain module. For a new family, register its CLI identifier and summary in the domain list and add its behavior check in `tests/catalogue/`.
2. Update the [family source map](catalogue/sources.tsv) with its builder, related Qatlib module if applicable, and literature numbers. Add new numbered entries to the [bibliography](catalogue/references.md).
3. Rebuild the catalogue and regenerate its reference page from the repository root. Document the tested inputs and observable under the matching identifier in [Checked specifications](catalogue/specifications.md), and link to the assertion at the revision examined. CI compares these identifiers with the executable registry.

```sh
lake build algorithm-circuits
.lake/build/bin/algorithm-circuits list | python3 scripts/render_catalogue_docs.py > docs/catalogue/families.md
bash scripts/check.sh
```

## Preview the English documentation

```sh
uv run --no-project --python 3.12 --with-requirements docs-requirements.txt mkdocs serve
```

For a release check, run the same command with `mkdocs build --strict` in place of `mkdocs serve`. Documentation changes on `main` publish through the Pages workflow. [Deployment history](https://github.com/quantum-atlas-ai/OracqVerify/actions/workflows/pages.yml)
