"""Bind and simulate each query, spectral, and walk circuit against an independent specification."""

import argparse
import json
import subprocess
from math import acos, asin, cos, pi, sin, sqrt
from pathlib import Path

import numpy as np
from oracq import Bits, Builder, bind, loads, simulate

CLI = Path(__file__).resolve().parents[2] / ".lake/build/bin/algorithm-circuits"
TOL = 2e-9


def equal(actual, expected):
    np.testing.assert_allclose(actual, expected, rtol=0, atol=TOL)


class Artifacts:
    def __init__(self, directory, cli, n, k):
        self.directory = directory
        self.cli = cli
        self.n = n
        self.k = k
        self.checked = []

    def artifact(self, name, kind):
        if self.directory is not None:
            return (self.directory / f"{name}.{kind}.json").read_text(encoding="utf-8")
        return subprocess.check_output(
            [self.cli, kind, name, str(self.n), str(self.k)], text=True, timeout=60)

    def run(self, name, providers=(), initial=None, transform=None):
        source = json.loads(self.artifact(name, "source"))
        program = loads(self.artifact(name, "rir"))
        assert source["entry"] == name.replace("-", "_")
        expected = {s["name"] for s in source["slots"]}
        assert expected == {key for key, _ in providers}, (name, expected)
        ports = {p["name"]: p["width"] for p in source["ports"]}
        assert source["readout"] in ports, (name, source.get("readout"))
        assert program.entry == source["entry"]
        assert [(r.name, r.type.width) for r in program.main.registers] == list(ports.items())
        assert dict(program.main.attributes)["readout_register"] == source["readout"]
        if providers:
            implementations = {}
            for slot, builder in providers:
                builder.name = "Provider_" + slot
                implementations[slot] = builder.finish()
            program = bind(program, implementations)
        if transform is not None:
            program = transform(program)
        state = simulate(program, initial=initial).amplitudes
        equal(sum(abs(amplitude) ** 2 for amplitude in state.values()), 1)
        self.checked.append(name)
        return state


def xor_table(width, answer, function, input_name="input", answer_name="answer"):
    builder = Builder("Table", {input_name: Bits(width), answer_name: Bits(answer)},
                      attributes={"oracle_paradigm": "database_xor"})
    for label in range(1 << width):
        value = function(label)
        if value:
            with builder.control(builder[input_name], label):
                for i in range(answer):
                    if value >> i & 1:
                        builder.x(builder[answer_name][i])
    return builder


def phase_table(width, predicate, port="input"):
    builder = Builder("Signs", {port: Bits(width)}, attributes={"oracle_paradigm": "phase_oracle"})
    for label in range(1 << width):
        if predicate(label):
            with builder.control(builder[port], label):
                builder.global_phase(pi)
    return builder


def evolution(width, angle, port="target"):
    builder = Builder("Eigenphase", {port: Bits(width)}, attributes={"oracle_paradigm": "unitary"})
    builder.gate("phase", builder[port][0], angle)
    return builder


def marginal(state, position, size):
    values = np.zeros(size)
    for index, amplitude in state.items():
        values[index[position]] += abs(amplitude) ** 2
    return values


def phase_distribution(angle, size):
    indices = np.arange(size)
    return np.abs(np.fft.fft(np.exp(1j * angle * indices)) / size) ** 2


def basis(size, label):
    result = np.zeros(size)
    result[label] = 1
    return result


def query_checks(run, n, k):
    size, bins = 1 << n, 1 << k
    target = size - 1
    result = run.run("deutsch-jozsa", [("promise_phase", phase_table(n, lambda x: x & 1))])
    equal(marginal(result, 0, size), basis(size, 1))
    result = run.run("bernstein-vazirani", [
        ("linear_xor", xor_table(n, 1, lambda x: (x & target).bit_count() % 2))])
    equal(marginal(result, 0, size), basis(size, target))
    equal(marginal(result, 1, 2), [1, 0])
    result = run.run("simon", [("periodic_xor", xor_table(n, n, lambda x: x & ~1))])
    equal(marginal(result, 0, size), [2 / size if x % 2 == 0 else 0 for x in range(size)])

    theta = asin(1 / sqrt(size))
    result = run.run("grover", [("marked_phase", phase_table(n, lambda x: x == target, "search"))])
    equal(marginal(result, 0, size)[target], sin((2 * k + 1) * theta) ** 2)
    result = run.run("fixed-point-search", [
        ("marked_xor", xor_table(n, 1, lambda x: x == target, "search", "mark"))])
    equal(marginal(result, 0, size)[target], 1 - (1 - 1 / size) ** (3 ** k))
    equal(marginal(result, 1, 2), [1, 0])
    result = run.run("quantum-counting", [("counted_phase", phase_table(n, lambda x: x == target, "search"))])
    equal(marginal(result, 1, bins), (phase_distribution(2*theta, bins) + phase_distribution(-2*theta, bins)) / 2)

    amplitude = asin(sqrt(0.2))
    for algorithm in ("amplitude-amplification", "amplitude-estimation"):
        provider = Builder("Preparation", {"data": Bits(n), "success": Bits(1)},
                           attributes={"oracle_paradigm": "unitary"})
        provider.h(provider["data"][0])
        provider.gate("ry", provider["success"], 2 * amplitude)
        result = run.run(algorithm, [("prepare_amplitude", provider)])
        if algorithm == "amplitude-amplification":
            equal(marginal(result, 1, 2)[1], sin((2 * k + 1) * amplitude) ** 2)
        else:
            expected = (phase_distribution(2*amplitude, bins) + phase_distribution(-2*amplitude, bins)) / 2
            equal(marginal(result, 2, bins), expected)

    angle = 0.375
    result = run.run("phase-estimation", [("evolution", evolution(n, angle))], {"target": 1})
    equal(marginal(result, 1, bins), phase_distribution(angle, bins))
    result = run.run("hadamard-test", [("overlap_unitary", evolution(n, angle))], {"target": 1})
    quadrature = (lambda x: x.real) if k % 2 else (lambda x: x.imag)
    equal(marginal(result, 1, 2)[0], (1 + quadrature(np.exp(1j*angle))) / 2)
    result = run.run("dqc1-trace", [("trace_unitary", evolution(n, angle))])
    equal(marginal(result, 2, 2)[0], (1 + quadrature((1 + np.exp(1j*angle)) / 2)) / 2)
    result = run.run("swap-test", initial={"left": 0, "right": 1})
    equal(marginal(result, 2, 2), [0.5, 0.5])
    result = run.run("destructive-swap-test", initial={"bell_readout": size})
    bell_sign = sum((-1)**((bits & (bits >> n)).bit_count()) * abs(a)**2 for (bits,), a in result.items())
    equal(bell_sign, 0)

    width = 2 * (n // 2)
    secret = (1 << width) - 1

    def bent(x):
        return sum((x >> i & 1) * (x >> (i + 1) & 1) for i in range(0, width, 2)) % 2

    result = run.run("bent-hidden-shift", [
        ("shifted_bent_phase", phase_table(width, lambda x: bent(x ^ secret))),
        ("dual_bent_phase", phase_table(width, bent))])
    equal(marginal(result, 0, 1 << width), basis(1 << width, secret))
    result = run.run("signed-forrelation", [("first_phase", phase_table(n, lambda _: False)),
                                            ("second_phase", phase_table(n, lambda x: x == 0))])
    equal(marginal(result, 1, 2)[0], (1 - 1 / sqrt(size)) / 2)

    period = size // 2
    result = run.run("cyclic-period-finding", [
        ("cyclic_function_xor", xor_table(n, n, lambda x: x % period, "exponent", "value"))])
    equal(marginal(result, 0, size), [1 / period if x % (size // period) == 0 else 0 for x in range(size)])
    result = run.run("quantum-order-finding")
    equal(marginal(result, 1, bins), sum(phase_distribution(2*pi*j/n, bins) for j in range(n)) / n)
    base = 3 % size
    providers = []
    for slot, shift in [("multiply_generator", 1), ("multiply_element", base)]:
        builder = Builder("CyclicShift", {"group": Bits(n)}, attributes={"oracle_paradigm": "unitary"})
        builder.add_const(builder["group"].reinterpret("uint"), shift)
        providers.append((slot, builder))
    result = run.run("abelian-discrete-log", providers)
    exponents = np.zeros((bins, bins, size))
    for left in range(bins):
        for right in range(bins):
            exponents[right, left, (1 + left + base*right) % size] = 1 / bins
    expected = (np.abs(np.fft.fft2(exponents, axes=(0, 1), norm="ortho"))**2).sum(axis=2)
    equal(marginal(result, 0, bins**2), expected.ravel())

    result = run.run("hidden-linear-function")

    def quadratic(x):
        diagonal = (x & k).bit_count()
        path = (x & (x >> 1)).bit_count()
        return (diagonal + 2 * path) % 4

    kernel = [x for x in range(size)
              if all((quadratic(x ^ y) - quadratic(x) - quadratic(y)) % 4 == 0 for y in range(size))]
    survivors = [z for z in range(size)
                 if all((z & x).bit_count() % 2 == quadratic(x) // 2 for x in kernel)]
    expect = [1 / len(survivors) if z in survivors else 0 for z in range(size)]
    equal(marginal(result, 0, size), expect)


def ry(theta):
    c, s = cos(theta/2), sin(theta/2)
    return np.array([[c, -s], [s, c]])


def compare_positions(result, expected):
    ports = len(next(iter(result)))
    actual = np.zeros_like(expected, dtype=complex)
    for key, value in result.items():
        indices = tuple(reversed(key))
        if any(i >= size for i, size in zip(indices, actual.shape, strict=True)):
            equal(abs(value), 0)
        else:
            actual[indices] = value
    assert ports == expected.ndim
    equal(actual, expected)


def cube_move(state):
    return np.array([row[np.arange(row.size) ^ (1 << axis)] for axis, row in enumerate(state)])


def grid_move(state, size):
    result = np.zeros_like(state)
    for direction, row in enumerate(state):
        axis = 1 if direction % 2 == 0 else 0
        result[direction ^ 2] = np.roll(row.reshape(size, size), 1 if direction < 2 else -1, axis).ravel()
    return result


def walk_checks(run, n, k):
    size = 1 << n
    uniform = 1 / sqrt(size)
    h = np.array([[1, 1], [1, -1]]) / sqrt(2)
    for name in ("coined-cycle-walk", "split-step-walk"):
        state = np.zeros((2, size))
        state[0, 0] = 1
        for _ in range(k):
            if name == "coined-cycle-walk":
                state = h @ state
                state[0], state[1] = np.roll(state[0], 1), np.roll(state[1], -1)
            else:
                state = ry(pi/3) @ state
                state[0] = np.roll(state[0], 1)
                state = ry(-pi/2) @ state
                state[1] = np.roll(state[1], -1)
        compare_positions(run.run(name), state)

    state = np.zeros((2, size, size))
    state[0, 0, 0] = 1
    for _ in range(k):
        for axis in (1, 0):
            state = (h @ state.reshape(2, size**2)).reshape(2, size, size)
            state[0], state[1] = np.roll(state[0], 1, axis), np.roll(state[1], -1, axis)
    compare_positions(run.run("alternate-grid-walk"), state.reshape(2, size**2))

    state = basis(size, 0)
    pair = ry(pi/2)
    for _ in range(k):
        rotated = (state.reshape(-1, 2) @ pair.T).ravel()
        shifted = np.roll(rotated, -1)
        state = np.roll((shifted.reshape(-1, 2) @ pair.T).ravel(), 1)
    compare_positions(run.run("staggered-cycle-walk"), state)

    state = np.zeros((n, size))
    state[:, 0] = 1/sqrt(n)
    for _ in range(k):
        state = cube_move(2*state.mean(axis=0) - state)
    compare_positions(run.run("coined-hypercube-walk"), state)

    pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
    state = np.zeros((len(pairs), size))
    state[:, (1 << (n//2)) - 1] = 1 / sqrt(len(pairs))
    for _ in range(k):
        state = 2*state.mean(axis=0) - state
        for direction, (left, right) in enumerate(pairs):
            label = np.arange(size)
            different = ((label >> left) ^ (label >> right)) & 1
            state[direction] = state[direction, label ^ (different * ((1 << left) | (1 << right)))]
    compare_positions(run.run("johnson-coined-walk"), state)

    state = np.zeros((size, size))
    state[0, 0] = 1
    for _ in range(k):
        state = (2*state.mean(axis=0) - state).T
    compare_positions(run.run("complete-graph-walk"), state)

    providers = []
    for slot, fixed, blank in [("prepare_transition_row", "left", "right"),
                                ("prepare_transition_column", "right", "left")]:
        builder = Builder("Transitions", {"left": Bits(n), "right": Bits(n)},
                          attributes={"oracle_paradigm": "unitary"})
        builder.h(builder[blank][0])
        for i in range(n):
            with builder.control(builder[fixed][i]):
                builder.x(builder[blank][i])
        providers.append((slot, builder))
    edge = np.zeros((size, size))
    edge[0, 0] = edge[1, 0] = 1/sqrt(2)
    groups = [np.array([i, i ^ 1]) for i in range(size)]
    for _ in range(k):
        for rows in (edge, edge.T):
            for i, labels in enumerate(groups):
                old = rows[labels, i].copy()
                rows[:, i] *= -1
                rows[labels, i] += old.sum()
    compare_positions(run.run("szegedy-walk", providers), edge)

    edge_ports = {"position": Bits(n), "neighbor": Bits(n)}
    prepare = Builder("Stationary", edge_ports, attributes={"oracle_paradigm": "unitary"})
    reflection = Builder("Reflection", edge_ports, attributes={"oracle_paradigm": "unitary"})
    for i in range(n):
        prepare.h(prepare["position"][i])
        reflection.h(reflection["position"][i])
    with reflection.control(reflection["position"], 0):
        reflection.global_phase(pi)
    for i in range(n):
        reflection.h(reflection["position"][i])
    reflection.global_phase(pi)
    mark = size - 1
    result = run.run("mnrs-walk-search", [("prepare_stationary_edge", prepare), ("walk_step", reflection),
                                          ("mark_vertex", phase_table(n, lambda x: x == mark, "position"))])
    state = np.full(size, uniform)
    for _ in range(k):
        state[mark] *= -1
        state = 2*state.mean() - state
    work = np.zeros((size, size, size))
    work[0, 0] = state
    compare_positions(result, work)

    state = np.full((n, size), 1/sqrt(n*size))
    for _ in range(k):
        marked = -state[:, mark]
        state = 2*state.mean(axis=0) - state
        state[:, mark] = marked
        state = cube_move(state)
    result = run.run("skw-search", [
        ("mark_vertex_xor", xor_table(n, 1, lambda x: x == mark, "position", "mark"))])
    compare_positions(result, np.stack([state, np.zeros_like(state)]))

    area = size**2
    mark = area - 1
    state = np.full((4, area), 1/sqrt(4*area))
    for _ in range(k):
        marked = -state[:, mark]
        state = 2*state.mean(axis=0) - state
        state[:, mark] = marked
        state = grid_move(state, size)
    def predicate():
        return xor_table(2*n, 1, lambda x: x == mark, "position", "mark")

    result = run.run("akr-grid-search", [("mark_site_xor", predicate())])
    compare_positions(result, np.stack([state, np.zeros_like(state)]))

    state = np.zeros((2, 4, area))
    state[1] = 1/sqrt(4*area)
    delta = acos(1/sqrt(2*n))
    for _ in range(k):
        state = (ry(-2*delta) @ state.reshape(2, -1)).reshape(state.shape)
        state[1, :, mark] -= 2 * state[1, :, mark].mean()
        state = (ry(2*delta) @ state.reshape(2, -1)).reshape(state.shape)
        state[1] = grid_move(2*state[1].mean(axis=0) - state[1], size)
        state[0] *= -1
    result = run.run("tulsi-grid-search", [("mark_site_xor", predicate())])
    certified = np.zeros((2, 2, 4, area))
    certified[:, 0] = state
    compare_positions(result, certified)

    time = k / 8
    expected = np.fft.ifft(np.exp(-2j*time*np.cos(2*pi*np.arange(size)/size)))
    compare_positions(run.run("continuous-cycle-walk"), expected)
    expected = np.array([cos(time)**(n - i.bit_count()) * (-1j*sin(time))**i.bit_count()
                         for i in range(size)])
    compare_positions(run.run("continuous-hypercube-walk"), expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, nargs="?", help="existing export directory")
    parser.add_argument("--cli", type=Path, default=CLI)
    parser.add_argument("--n", type=int, default=2)
    parser.add_argument("--k", type=int, default=2)
    args = parser.parse_args()
    run = Artifacts(args.directory, args.cli, args.n, args.k)
    query_checks(run, args.n, args.k)
    walk_checks(run, args.n, args.k)
    assert len(set(run.checked)) == 33
    print(json.dumps({"checked": run.checked, "n": args.n, "k": args.k}))


if __name__ == "__main__":
    main()
