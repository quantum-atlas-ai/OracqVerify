#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

oracq_requirement='oracq @ git+https://github.com/IAI-USTC-Quantum/oracq.git@3dbd194f0cae2217d41112123db2aadb74a44caf'
uv run --no-project --with "$oracq_requirement" python scripts/export_open_bell.py --check
uv run --no-project --with "$oracq_requirement" python scripts/export_deutsch_jozsa.py --check
lake build
uv run --no-project --with "$oracq_requirement" python scripts/check_grover.py
uv run --no-project --with "$oracq_requirement" python scripts/check_wide_cases.py
uv run --no-project --with "$oracq_requirement" python scripts/check_approximate_phase.py --repetitions 1
uv run --no-project --with "$oracq_requirement" python scripts/check_translation.py
uv run --no-project --with "$oracq_requirement" python scripts/check_replacements.py
uv run --no-project --with "$oracq_requirement" python scripts/check_generated.py
uv run --no-project --with "$oracq_requirement" python scripts/check_lchs_semantics.py

catalogue_oracq='oracq @ git+https://github.com/IAI-USTC-Quantum/oracq.git@c69f63eeb6c9e03e10eae51356c1e42e2c8d607c'
OPENBLAS_NUM_THREADS=1 uv run --no-project --with "$catalogue_oracq" --with 'numpy==2.2.6' \
  python OracqVerify/AlgorithmCircuits/test_catalogue.py
