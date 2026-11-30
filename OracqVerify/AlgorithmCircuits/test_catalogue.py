"""Export the catalogue, validate its RIR and run the algorithm-specific reference cases."""

import argparse
import json
import subprocess
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
import test_families
import test_protocols
import test_queries
from oracq import loads, simulate, validate


def command(*args):
    return subprocess.check_output(args, text=True)


def verify_pair(verifier, folder, name):
    source = folder / f"{name}.source.json"
    rir = folder / f"{name}.rir.json"
    result = json.loads(command(verifier, "verify-translation", source, rir))
    assert result["verified"] and result["entry"] == name.replace("-", "_"), name
    return result


def verify_runtime(folder, names):
    for name in names:
        program = validate(loads((folder / f"{name}.rir.json").read_text()))
        source = json.loads((folder / f"{name}.source.json").read_text())
        assert source["entry"] == program.entry == name.replace("-", "_")
        assert [(p["name"], p["width"]) for p in source["ports"]] == [
            (r.name, r.type.width) for r in program.main.registers
        ]
        assert source["readout"] == dict(program.main.attributes)["readout_register"]
        assert {s["name"] for s in source["slots"]} == {m.name for m in program.modules if m.body is None}


def check_weighted_graph(cli, root, verifier):
    folder = root / "weighted"
    folder.mkdir(exist_ok=True)
    config = folder / "graph.json"

    def rational(a, b):
        return {"num": a, "den": b}

    graph = {
        "vertices": 4,
        "edges": [
            {"u": 0, "v": 3, "weight": rational(1, 2)},
            {"u": 1, "v": 3, "weight": rational(-2, 3)},
        ],
        "layers": [
            {"gamma": rational(1, 3), "beta": rational(-3, 4)},
            {"gamma": rational(1, 7), "beta": rational(2, 9)},
        ],
    }
    config.write_text(json.dumps(graph))
    for kind in ("source", "rir"):
        (folder / f"maxcut-qaoa.{kind}.json").write_text(command(cli, kind, "maxcut-qaoa", config))
    program = loads((folder / "maxcut-qaoa.rir.json").read_text())
    state = test_families.vector(simulate(program).amplitudes, 16)
    expected = np.ones(16, dtype=complex) / 4
    energies = np.array(
        [
            0.5 * (-1) ** ((x ^ (x >> 3)) & 1) - 2 / 3 * (-1) ** (((x >> 1) ^ (x >> 3)) & 1)
            for x in range(16)
        ]
    )
    for gamma, beta in [(1 / 3, -3 / 4), (1 / 7, 2 / 9)]:
        expected *= np.exp(0.5j * gamma * energies)
        flip = np.cos(beta) * np.eye(2) - 1j * np.sin(beta) * test_families.X
        expected = test_families.pauli(4, dict.fromkeys(range(4), flip)) @ expected
    np.testing.assert_allclose(state, expected, rtol=0, atol=2e-9)
    if verifier:
        verify_pair(verifier, folder, "maxcut-qaoa")
    for invalid in [
        {"u": 3, "v": 3, "weight": rational(1, 2)},
        {"u": 4, "v": 3, "weight": rational(1, 2)},
        {"u": 0, "v": 3, "weight": rational(1, 0)},
    ]:
        config.write_text(json.dumps({**graph, "edges": [invalid]}))
        assert subprocess.run(
            [cli, "rir", "maxcut-qaoa", config], capture_output=True, check=False
        ).returncode
    config.write_text(json.dumps(graph))


def check(cli, root, verifier):
    rows = json.loads(command(cli, "list"))
    names = {row["id"] for row in rows}
    assert len(names) == len(rows) >= 100
    summaries = {"categories": dict(Counter(row["category"] for row in rows)), "cases": []}
    previous = {}
    for n, k in [(2, 2), (3, 3)]:
        folder = root / f"{n}-{k}"
        command(cli, "batch", str(n), str(k), folder)
        assert {p.name.removesuffix(".rir.json") for p in folder.glob("*.rir.json")} == names
        verify_runtime(folder, names)
        source = {name: (folder / f"{name}.source.json").read_bytes() for name in names}
        if previous:
            # Some families round to an admissible size (the bent function needs even width).
            for name in names:
                if previous[name] == source[name]:
                    other = command(cli, "source", name, "4", "4").encode()
                    assert other != source[name], f"{name} ignored every parameter probe"
        previous = source
        verified = 0
        if verifier:
            with ThreadPoolExecutor(max_workers=4) as workers:
                verified = sum(
                    r["verified"]
                    for r in workers.map(partial(verify_pair, verifier, folder), sorted(names))
                )
        checked = test_families.check(folder, n, k)
        run = test_queries.Artifacts(folder, cli, n, k)
        test_queries.query_checks(run, n, k)
        test_queries.walk_checks(run, n, k)
        test_protocols.communication_checks(run, n, k)
        test_protocols.distillation_checks(run, k)
        test_protocols.correction_checks(run, k)
        assert checked | set(run.checked) == names
        summaries["cases"].append(
            {
                "n": n,
                "k": k,
                "validated": len(names),
                "simulated": len(names),
                "translation_checks": verified,
            }
        )
    scale = root / "scale"
    scale.mkdir(exist_ok=True)
    for kind in ("source", "rir"):
        output = command(cli, kind, "grover", "128", "1000000")
        (scale / f"grover.{kind}.json").write_text(output)
    open_rir = json.loads((scale / "grover.rir.json").read_text())
    validate(loads(json.dumps(open_rir)))
    entry = next(m for m in open_rir["modules"] if m["name"] == open_rir["entry"])
    assert entry["registers"][0]["type"]["width"] == 128
    assert [inst["count"] for inst in entry["body"] if inst["tag"] == "Repeat"] == [1_000_000]
    probe = {"width": 128, "rounds": 1_000_000, "rir_bytes": (scale / "grover.rir.json").stat().st_size}
    if verifier:
        proof = verify_pair(verifier, scale, "grover")
        probe["logical_slot_calls"] = proof["logical_slot_calls"]
        assert probe["logical_slot_calls"] == 1_000_000
    summaries["scale"] = probe
    for bad in [
        ["rir", "grover", "0", "1"],
        ["source", "unknown", "2", "1"],
        ["source", "grover", "2", "0"],
    ]:
        assert subprocess.run([cli, *bad], capture_output=True, check=False).returncode != 0
    check_weighted_graph(cli, root, verifier)
    summaries["custom_weighted_graph"] = True
    return summaries


def test_static_catalogue(tmp_path):
    check(test_queries.CLI, tmp_path, verifier=None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, default=test_queries.CLI)
    parser.add_argument("--verifier", type=Path, help="optional binary supporting verify-translation")
    parser.add_argument("--artifacts", type=Path, help="retain generated JSON in this directory")
    args = parser.parse_args()
    with TemporaryDirectory() as temp:
        root = args.artifacts or Path(temp)
        root.mkdir(exist_ok=True, parents=True)
        print(json.dumps(check(args.cli, root, args.verifier), indent=2))


if __name__ == "__main__":
    main()
