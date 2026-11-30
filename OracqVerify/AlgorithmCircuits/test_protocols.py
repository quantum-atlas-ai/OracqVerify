"""Check communication readouts, Bell-pair processing, and coherent Pauli recovery."""

import argparse
import json
from dataclasses import replace
from math import pi, sqrt
from pathlib import Path

from oracq import Bits, Builder
from test_queries import CLI, Artifacts, basis, equal, marginal


def operation_block(program, gates):
    builder = Builder("TestBoundary", {r.name: r.type for r in program.main.registers})
    for name, register, wire, *angle in gates:
        builder.gate(name, builder[register][wire], *angle)
    return builder.finish().module.body


def boundary(before=(), after=()):
    def transform(program):
        prefix = operation_block(program, before)
        suffix = operation_block(program, after)
        main = replace(program.main, body=prefix + program.main.body + suffix)
        return replace(program, modules=tuple(main if m.name == main.name else m for m in program.modules))

    return transform


def bell_preparation(x=0, z=0):
    builder = Builder("BellSource", {"pair": Bits(2)}, attributes={"oracle_paradigm": "unitary"})
    builder.h(builder["pair"][0])
    with builder.control(builder["pair"][0]):
        builder.x(builder["pair"][1])
    if x:
        builder.x(builder["pair"][1])
    if z:
        builder.z(builder["pair"][0])
    return builder


def channel(width, gate=None):
    builder = Builder("Transmission", {"signal": Bits(width)}, attributes={"oracle_paradigm": "unitary"})
    if gate:
        builder.gate(gate, builder["signal"][0])
    return builder


def pauli(width, wire, error):
    builder = Builder("Error", {"block": Bits(width)}, attributes={"oracle_paradigm": "unitary"})
    if "x" in error:
        builder.x(builder["block"][wire])
    if "z" in error:
        builder.z(builder["block"][wire])
    return builder


def communication_checks(run, n, k):
    size = 1 << n
    message = size - 2
    superposed = [("h", "payload", 0), ("phase", "payload", 0, pi/2)]
    recovery = [("phase", "bob", 0, -pi/2), ("h", "bob", 0)]
    state = run.run("quantum-teleportation", initial={"payload": message},
                    transform=boundary(superposed, recovery))
    equal(marginal(state, 2, size), basis(size, message))
    equal(marginal(state, 0, size), [1/size] * size)
    equal(marginal(state, 1, size), [1/size] * size)

    packed = (message << n) | 1
    state = run.run("superdense-coding", initial={"message": packed})
    equal(marginal(state, 1, size**2), basis(size**2, packed))
    state = run.run("entanglement-swapping")
    assert len(state) == size**3
    for (left, _, right), amplitude in state.items():
        assert left == right
        equal(amplitude, 1/sqrt(size**3))

    state = run.run("ghz-secret-sharing", initial={"secret": 1})
    shares = 1 << (n + 1)
    equal(marginal(state, 1, shares), [2/shares if i.bit_count() % 2 else 0 for i in range(shares)])
    state = run.run("ghz-mermin-test")
    expected_parity = int(k % 4 != 0)
    equal(marginal(state, 0, 8), [0.25 if i.bit_count() % 2 == expected_parity else 0 for i in range(8)])

    basis_mask = size - 1
    state = run.run("bb84", [("channel", channel(n))],
                    {"key": message, "alice_basis": basis_mask, "bob_basis": basis_mask ^ 1})
    equal(marginal(state, 3, size), (basis(size, message) + basis(size, message ^ 1)) / 2)
    state = run.run("bbm92", [("channel", channel(n))],
                    {"alice_basis": basis_mask, "bob_basis": basis_mask})
    equal(marginal(state, 2, size**2), [1 / size if i % size == i // size else 0 for i in range(size**2)])

    state = run.run("quantum-one-time-pad", [("channel", channel(n, "h"))], {"x_key": 1},
                    boundary(after=[("h", "message", 0)]))
    equal(marginal(state, 0, size), basis(size, 1))


def packed(value, width, count):
    return sum(value << (width * i) for i in range(count))


def distillation_checks(run, rounds):
    def inputs(phase_error):
        return [("prepare_source_pair", bell_preparation()),
                ("prepare_test_pair", bell_preparation(z=phase_error))]

    accepted = {sum(3 << (2*i) for i in range(rounds) if label >> i & 1)
                for label in range(1 << rounds)}
    size = 1 << (2 * rounds)
    expected = [1 / (1 << rounds) if i in accepted else 0 for i in range(size)]
    state = run.run("bbpssw-distillation", inputs(1))
    equal(marginal(state, 1, size), expected)
    for record in accepted:
        equal(state[(0, record)], (-1)**rounds * state[(3, record)])
    state = run.run("dejmps-distillation", inputs(1))
    equal(sum(abs(amplitude)**2 for (_, test), amplitude in state.items() if test in accepted), 0)
    equal(sum(abs(amplitude)**2 for (_, test), amplitude in state.items() if test % 4 in (1, 2)), 1)
    state = run.run("dejmps-distillation", inputs(0))
    equal(marginal(state, 1, size), expected)
    for record in accepted:
        equal(state[(0, record)], state[(3, record)])


def correction_checks(run, rounds):
    interference = [
        boundary(before=[("h", "payload", 0)], after=[("h", "payload", 0)]),
        boundary(before=[("h", "payload", 0), ("phase", "payload", 0, pi/2)],
                 after=[("phase", "payload", 0, -pi/2), ("h", "payload", 0)]),
    ]
    triple = [3, 1, 2]
    cases = [
        ("repetition-error-correction", 3, ("x",)),
        ("shor-error-correction", 9, ("x", "xz", "z")),
        ("steane-error-correction", 7, ("x", "xz", "z")),
        ("four-qubit-error-detection", 4, ("x", "xz", "z")),
    ]
    for name, width, errors in cases:
        for wire, error in [(0, "")] + [(wire, err) for wire in range(width) for err in errors]:
            if name == "four-qubit-error-detection":
                size = 1 << (2 * rounds)
                payload = packed(3, 2, rounds)
                state = run.run(name, [("pauli_noise", pauli(width, wire, error))], {"payload": payload})
                syndrome = packed(int("x" in error) + 2 * int("z" in error), 2, rounds)
                equal(marginal(state, 2, size), basis(size, syndrome))
                if not error:
                    equal(marginal(state, 0, size), basis(size, payload))
                continue
            if width == 3:
                single = triple[wire] if "x" in error else 0
                syndrome = (packed(single, 2, rounds),)
            elif width == 9:
                bit = triple[wire % 3] << (2 * (wire // 3)) if "x" in error else 0
                phase = triple[wire // 3] if "z" in error else 0
                syndrome = (packed(bit, 6, rounds), packed(phase, 2, rounds))
            else:
                column = [3, 1, 2, 4, 5, 6, 7][wire]
                syndrome = (packed(column if "x" in error else 0, 3, rounds),
                            packed(column if "z" in error else 0, 3, rounds))
            expected = (0, 0, *syndrome)
            for check in interference:
                state = run.run(name, [("pauli_noise", pauli(width, wire, error))], transform=check)
                for key, amplitude in state.items():
                    if abs(amplitude) > 1e-9:
                        assert key == expected, (name, error, wire, key, expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, nargs="?", help="existing export directory")
    parser.add_argument("--cli", type=Path, default=CLI)
    parser.add_argument("--n", type=int, default=2)
    parser.add_argument("--k", type=int, default=2)
    args = parser.parse_args()
    run = Artifacts(args.directory, args.cli, args.n, args.k)
    communication_checks(run, args.n, args.k)
    distillation_checks(run, args.k)
    correction_checks(run, args.k)
    assert len(set(run.checked)) == 14
    print(json.dumps({"checked": sorted(set(run.checked)), "runs": len(run.checked), "n": args.n, "k": args.k}))


if __name__ == "__main__":
    main()
