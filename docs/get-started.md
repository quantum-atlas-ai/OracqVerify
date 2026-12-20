# Getting started

Generate an open Deutsch–Jozsa circuit and ask Lean to check it against the registered theorem. You need Git and Elan for this example. Python and uv are used later to prepare bindings and run the reproduction suite. [Install Elan](https://github.com/leanprover/elan) · [Install uv](https://docs.astral.sh/uv/)

## Build the verifier

```sh
git clone https://github.com/quantum-atlas-ai/OracqVerify.git
cd OracqVerify
lake build oracq-verify
```

The repository pins Lean 4.35.0 and its public dependencies. On a fresh machine, you can fetch precompiled Qatlib artifacts with `lake exe @Qatlib/get_cache` before the build. Run all subsequent commands from the repository root.

## Generate a three-bit caller

```sh
verifier=.lake/build/bin/oracq-verify
"$verifier" list
theorem=OracqVerify.Generators.DeutschJozsa.generate_correct
"$verifier" generate "$theorem" 3 > dj.open.json
```

The registry lists two theorem-backed generators. Deutsch–Jozsa accepts a positive address width. The Grover generator takes a marked address between zero and three. Use the theorem name printed by `list` as the first argument to `generate`.

## Check the open program

```sh
"$verifier" verify "$theorem" dj.open.json 3
```

```json
{"mode":"open","theorem":"OracqVerify.Generators.DeutschJozsa.generate_correct","verified":true}
```

Here `3` is the width of the address register. The checker reads the serialized caller and checks it for that theorem and width. The Deutsch–Jozsa readout rule assumes a constant or balanced Boolean function. Under that promise, a zero address readout identifies the constant case.

## Choose the next example

- To supply an implementation for an open slot and check the resulting program, follow the gate and QRAM example. [Bind a Grover oracle](binding.md)
- To emit one of the 112 static circuit families, build the other executable with `lake build algorithm-circuits`. [Generate circuits](catalogue/index.md)
- To build open programs, bind realizations, and estimate logical resources in Python, visit the companion [OracQ documentation ↗](https://iai-ustc-quantum.github.io/oracq/) and [Strategic Roadmap ↗](https://iai-ustc-quantum.github.io/oracq/roadmap.html).
- To run the full suite with pinned Python dependencies, use `bash scripts/check.sh`. [Reproduce the paper](research.md)
