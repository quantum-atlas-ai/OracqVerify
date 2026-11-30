"""Independent small-instance references for the arithmetic, state, simulation and measurement families."""

from collections import Counter
from itertools import product
from math import comb, cos, pi, sin, sqrt
from pathlib import Path

import numpy as np
from oracq import Bits, Builder, bind, loads, simulate
from test_queries import equal


class Cases:
    def __init__(self, folder):
        self.folder = Path(folder)
        self.checked = set()
        self.programs = {}

    def run(self, name, initial=None, bindings=None):
        if name not in self.programs:
            self.programs[name] = loads((self.folder / f"{name}.rir.json").read_text())
        program = self.programs[name]
        if bindings:
            program = bind(program, {slot: b.finish() for slot, b in bindings.items()})
        state = simulate(program, initial=initial).amplitudes
        equal(sum(abs(a) ** 2 for a in state.values()), 1)
        self.checked.add(name)
        return state


def basis_only(state, values):
    equal(state.get(values, 0), 1)


def vector(state, size):
    return np.array([state.get((i,), 0j) for i in range(size)])


def arithmetic(c, n, k):
    size = 1 << n
    xs = range(size)
    fourier = np.exp(2j * pi * np.outer(xs, xs) / size) / sqrt(size)
    for a in xs:
        equal(vector(c.run("quantum-fourier-transform", {"data": a}), size), fourier[:, a ^ k % size])
        # Tag the detail at each wavelet scale by its lowest nonzero bit.
        haar = np.zeros(size)
        point = a ^ k % size
        haar[0] = 1 / sqrt(size)
        for level in range(n):
            detail = (point >> (level + 1) << (level + 1)) + (1 << level)
            haar[detail] = (-1) ** (point >> level & 1) / sqrt(2 ** (level + 1))
        equal(vector(c.run("haar-wavelet-transform", {"data": a}), size), haar)
        x = a ^ (k % size)
        basis_only(c.run("hamming-weight", {"input": a}), (x, x.bit_count()))
        basis_only(c.run("odd-constant-multiplication", {"data": a}), ((a * (2 * k + 1)) % size,))
        divisor = k % (size - 1) + 1
        basis_only(c.run("restoring-division", {"remainder": a}), (a % divisor, a // divisor))
        reg = a
        for _ in range(k):
            bit = ((reg & (1 | (k << 1))).bit_count()) % 2
            reg = reg // 2 + bit * (size // 2)
        basis_only(c.run("linear-feedback-shift-register", {"data": a}), (reg,))
        for b in xs:
            for adder in ("cuccaro-adder", "draper-adder"):
                carry = (0,) if adder == "cuccaro-adder" else ()
                basis_only(c.run(adder, {"addend": a, "sum": b}), (x, (x + b) % size) + carry)
            basis_only(c.run("unsigned-comparison", {"left": a, "right": b}), (x, b, int(x < b)))
            basis_only(
                c.run("schoolbook-multiply-accumulate", {"lhs": a, "rhs": b, "product": 1}),
                (x, b, (x * b + 1) % (size * size)),
            )
            poly = 0
            for j in range(n):
                if b >> j & 1:
                    poly ^= x << j
            basis_only(c.run("binary-polynomial-multiply", {"lhs": a, "rhs": b}), (x, b, poly))
    for keys in product([0, size // 2, size - 1], repeat=3):
        packed = sum(x << (n * i) for i, x in enumerate(keys))
        result = c.run("reversible-insertion-sort", {"keys": packed ^ k})
        sorted_packed = sum(x << (n * i) for i, x in enumerate(sorted(keys)))
        equal(sum(abs(a) ** 2 for (y, _), a in result.items() if y == sorted_packed), 1)


def slater_amplitudes(modes, electrons, rotations):
    # Rotate occupied one-particle orbitals, then take their exterior product in the Fock basis.
    orbitals = np.eye(modes)[:, :electrons]
    for i, j, angle in rotations:
        s, c = sin(angle / 2), cos(angle / 2)
        orbitals[[i, j]] = np.array([[c, s], [-s, c]]) @ orbitals[[i, j]]
    result = np.zeros(1 << modes)
    for x in range(len(result)):
        if x.bit_count() == electrons:
            rows = [b for b in range(modes) if x >> b & 1]
            result[x] = np.linalg.det(orbitals[rows])
    return result


def preparation(c, n, k):
    size = 1 << n
    d = 1 + (k - 1) % n
    result = c.run("cat-state-preparation")
    equal(result[(0,)], 1 / sqrt(2))
    equal(result[(size - 1,)], np.exp(1j * pi / k) / sqrt(2))
    equal(
        vector(c.run("dicke-state-preparation"), size),
        [int(x.bit_count() == d) / sqrt(comb(n, d)) for x in range(size)],
    )
    mass = np.arange(size) * 2 + 1 + 2 * k
    equal(vector(c.run("grover-rudolph-loading"), size), np.sqrt(mass / mass.sum()))
    bayes, graph, ising = [], [], []
    for x in range(size):
        p, edges = 1, 0
        for i in range(n):
            v = (x >> max(0, i - 2)) % (1 << min(2, i))
            one = (1 + (k + i + v * v) % 7) / 8
            p *= one if x >> i & 1 else 1 - one
            edges += sum((x >> i & x >> j & 1) for j in range(i) if i == j + 1 or k >> (i - j - 1) & 1)
        walls = ((x ^ (x >> 1)) % (size // 2)).bit_count()
        ising.append(sqrt(0.5 * (1 / (k + 2)) ** walls * ((k + 1) / (k + 2)) ** (n - 1 - walls)))
        graph.append((-1) ** edges / sqrt(size))
        bayes.append(sqrt(p))
    equal(vector(c.run("bayesian-network-qsample"), size), bayes)
    equal(vector(c.run("graph-state-preparation"), size), graph)
    equal(vector(c.run("coherent-ising-gibbs"), size), ising)
    slater = c.run("slater-determinant-preparation")
    rotations = [
        (i, i + 1, pi / (i + layer + 2)) for layer in range(k) for i in range(n - 1) if i % 2 == layer % 2
    ]
    equal(vector(slater, size), slater_amplitudes(n, (n + 1) // 2, rotations))
    tfd = c.run("thermofield-double")
    for x in range(size):
        p = np.prod(
            [
                1 / (1 + (k + 1) * (i + 1)) if x >> i & 1 else 1 - 1 / (1 + (k + 1) * (i + 1))
                for i in range(n)
            ]
        )
        equal(tfd.get((x, x), 0), sqrt(p))
    trans = c.run("amplitude-transduction")
    unary = c.run("unary-amplitude-loading")
    for x in range(size):
        equal(trans.get((x, 1), 0), sin(pi * x / (2 * k * size)) / sqrt(size))
        basis_only(
            c.run("quantum-read-only-memory", {"address": x, "word": 1}), (x, 1 ^ ((x * x + k) % size))
        )
    for i in range(n):
        equal(unary[(1 << i,)], sqrt((k + i) / (n * k + n * (n - 1) / 2)))
    hidden = c.run("hidden-markov-sampling")
    for (x, y), value in hidden.items():
        errors = (x ^ y).bit_count()
        equal(value, ising[x] * sqrt((1 / (k + 3)) ** errors * ((k + 2) / (k + 3)) ** (n - errors)))


I = np.eye(2)
X = np.array([[0, 1], [1, 0]])
Y = np.array([[0, -1j], [1j, 0]])
Z = np.diag([1, -1])


def pauli(n, mapping):
    op = np.ones((1, 1))
    for i in reversed(range(n)):
        op = np.kron(op, mapping.get(i, I))
    return op


def evolve(v, op, theta):
    return cos(theta / 2) * v - 1j * sin(theta / 2) * (op @ v)


def dynamics(c, n, k):
    size = 1 << n
    start = np.eye(size, dtype=complex)[:, 1]

    def check(name, expected, initial=1):
        equal(vector(c.run(name, {"data": initial}), len(expected)), expected)

    bonds = [pauli(n, {i: Z, i + 1: Z}) for i in range(n - 1)]
    fields = [pauli(n, {i: X}) for i in range(n)]
    heis = [pauli(n, {i: p, i + 1: p}) for i in range(n - 1) for p in (X, Y, Z)]
    v, w = start.copy(), start.copy()
    for _ in range(k):
        for op in bonds:
            v = evolve(v, op, 2 / k)
        for op in fields:
            v = evolve(v, op, 1 / k)
        for op in heis + heis[::-1]:
            w = evolve(w, op, 1 / k)
    check("ising-product-formula", v)
    check("heisenberg-strang", w)
    f = np.exp(2j * pi * np.outer(np.arange(size), np.arange(size)) / size) / sqrt(size)
    pos = np.exp(-1j * pi * np.arange(size) ** 2 / (2 * k * size))
    mom = np.exp(-1j * pi * (np.fft.fftfreq(size) * size) ** 2 / (k * size))
    v = start.copy()
    for _ in range(k):
        v = pos * (f.conj().T @ (mom * (f @ (pos * v))))
    check("split-operator-schrodinger", v)
    v = start.copy()
    seed = (n + k) % 2147483646 + 1
    for _ in range(k):
        seed = seed * 48271 % 2147483647
        v = evolve(v, (fields + bonds)[seed % (2 * n - 1)], 2 * (2 * n - 1) / k)
    check("qdrift", v)
    imag = c.run("imaginary-time-filter")
    for x in range(size):
        walls = ((x ^ (x >> 1)) % (size // 2)).bit_count()
        equal(imag.get((x, 0), 0), 1 / sqrt(size * (k + 1) ** walls))
    # Identical pure copies and a matching system are SWAP eigenstates.
    density = c.run(
        "density-matrix-exponentiation", {"system": 1, "copies": sum(1 << (n * i) for i in range(k))}
    )
    equal(density[(1, sum(1 << (n * i) for i in range(k)), 0)], np.exp(-1j))
    # Single-particle Hubbard propagation has no on-site interaction, and only visits equal spins.
    amplitudes = np.eye(n, dtype=complex)[:, 0]
    for _ in range(k):
        amplitudes = amplitudes.copy()
        for i in range(n - 1):
            u, v = amplitudes[i : i + 2]
            amplitudes[i : i + 2] = (
                cos(1 / k) * u + 1j * sin(1 / k) * v,
                1j * sin(1 / k) * u + cos(1 / k) * v,
            )
    state = c.run("hubbard-jordan-wigner", {"data": 1})
    for i, value in enumerate(amplitudes):
        equal(state.get((1 << (2 * i),), 0), value)
    state = c.run("fermionic-swap-network", {"data": 3})
    equal(sum(abs(a) ** 2 for (x,), a in state.items() if x.bit_count() == 2), 1)
    v = start.copy()
    for _ in range(k):
        for i in range(n):
            v = evolve(v, pauli(n, {i: Y}), pi / 2)
        for j in range(n):
            for i in range(j):
                v = evolve(v, pauli(n, {i: Z, j: Z}), 1 / n)
    check("quantum-kicked-top", v)
    v = np.ones(size, dtype=complex) / sqrt(size)
    for t in range(k):
        s = (2 * t + 1) / (2 * k)
        for op in fields:
            v = evolve(v, op, -2 * (1 - s) / k)
        for op in bonds:
            v = evolve(v, op, -2 * s / k)
        v = evolve(v, pauli(n, {0: Z}), s / k)
    check("digitized-quantum-annealing", v, 0)
    # Starting in the plaquette +1 sector, independent expansion of commuting star rotations.
    stars = []

    def edge(x, y, d):
        return 2 * ((x % n) + n * (y % n)) + d

    for x, y in product(range(n), repeat=2):
        stars.append(
            sum(1 << b for b in (edge(x, y, 0), edge(x, y, 1), edge(x - 1, y, 0), edge(x, y - 1, 1)))
        )
    expected = {0: np.exp(1j * n * n / k)}
    for mask in stars:
        mixed = Counter()
        for x, value in expected.items():
            mixed[x] += cos(1 / k) * value
            mixed[x ^ mask] += 1j * sin(1 / k) * value
        expected = mixed
    toric = c.run("toric-code-evolution")
    for x, value in expected.items():
        equal(toric.get((x,), 0), value)


def theta(layer, site):
    return pi * (1 + ((layer + 1) * (site + 2)) % 11) / 17


def cnot_vector(v, a, b):
    permutation = [x ^ ((x >> a & 1) << b) for x in range(len(v))]
    return v[permutation]


def trial(v, n, depth):
    for layer in range(depth):
        for i in range(n):
            v = evolve(v, pauli(n, {i: Y}), theta(layer, i))
        for i in range(n - 1):
            v = cnot_vector(v, i, i + 1)
    return v


def flat(state, widths):
    output = np.zeros(1 << sum(widths), complex)
    for registers, value in state.items():
        label = sum(x << sum(widths[:i]) for i, x in enumerate(registers))
        output[label] = value
    return output


def variational(c, n, k):
    size = 1 << n
    zero = np.eye(size, dtype=complex)[:, 0]
    uniform = np.ones(size, dtype=complex) / sqrt(size)
    xx = [pauli(n, {i: X}) for i in range(n)]
    yy = [pauli(n, {i: Y}) for i in range(n)]
    zz = [pauli(n, {i: Z, i + 1: Z}) for i in range(n - 1)]
    v, w = uniform.copy(), np.eye(size, dtype=complex)[:, (1 << (n // 2)) - 1]
    born = zero.copy()
    label = zero.copy()
    for l in range(k):
        for p in zz:
            v = evolve(v, p, -theta(l, 1))
            w = evolve(w, p, theta(l, 1))
        for i in range(n):
            v = evolve(v, xx[i], 2 * theta(l, 2))
            born = evolve(born, yy[i], theta(l, i))
            label = evolve(label, pauli(n, {i: Z}), theta(k, i))
            label = evolve(label, yy[i], theta(l, i))
        for i in range(n - 1):
            for p in [X, Y]:
                w = evolve(w, pauli(n, {i: p, i + 1: p}), theta(l, 2))
            born = evolve(born, pauli(n, {i: X, i + 1: X}), theta(l + 1, i))
            label *= [(-1) ** (x >> i & x >> (i + 1) & 1) for x in range(size)]
    for name, expected in [
        ("maxcut-qaoa", v),
        ("balanced-bisection-xy-qaoa", w),
        ("quantum-circuit-born-machine", born),
        ("data-reuploading-classifier", label),
    ]:
        equal(vector(c.run(name), size), expected)
    mis = c.run("independent-set-alternating-operator")
    equal(sum(abs(a) ** 2 for (x,), a in mis.items() if not (x & (x >> 1))), 1)
    assert abs(mis[(0,)]) < 1 - 1e-6

    v = trial(zero, n, k)
    had = np.array([[1, 1], [1, -1]]) / sqrt(2)
    vqe_state = trial(zero, n, (k + 1) // 2)
    expected = pauli(n, {i: had for i in range(n)}) @ vqe_state if k % 2 == 0 else vqe_state
    equal(vector(c.run("variational-eigensolver-shot"), size), expected)
    equal(flat(c.run("quantum-autoencoder"), [n // 2, n - n // 2]), v)
    uc = c.run("unitary-coupled-cluster-singles")
    rotations = [(i, j, theta(k, i + j)) for i in range(n) for j in range(n, 2 * n)]
    equal(vector(uc, size**2), slater_amplitudes(2 * n, n, rotations))

    def feature(sample):
        ret = uniform.copy()
        for i in range(n):
            ret *= [np.exp(1j * theta(sample, i) * (x >> i & 1)) for x in range(size)]
        for i, p in enumerate(zz):
            ret = evolve(ret, p, theta(sample, i) * theta(sample, i + 1))
        return ret

    result = c.run("quantum-kernel-estimation")
    equal(result[(0,)], np.vdot(feature(k + 1), feature(k)))
    xz = pauli(n, {0: X, n - 1: Z})
    geom = c.run("quantum-geometric-tensor-shot")
    equal(sum(abs(a) ** 2 * (-1) ** probe for (_, probe), a in geom.items()), np.vdot(v, xz @ v).real)
    grad = c.run("parameter-shift-gradient")
    for flag in (0, 1):
        shifted = evolve(zero, yy[0], theta(k, 0) + (2 * flag - 1) * pi / 2)
        equal([grad.get((x + size * flag,), 0) for x in range(size)], trial(shifted, n, k) / sqrt(2))

    # The pooled wire is reduced by tracing out the retired features. Check both populations.
    raw = np.eye(size, dtype=complex)[:, size - 1]
    active = list(range(n))
    level = 0
    while len(active) > 1:
        for j, (a, b) in enumerate(zip(active[::2], active[1::2])):
            raw = evolve(raw, pauli(n, {a: X, b: X}), theta(k, level))
            raw = evolve(raw, yy[b], theta(level, j))
            rotated = evolve(raw, yy[a], theta(k + level, j))
            raw = np.where(np.arange(size) >> b & 1, rotated, raw)
        active = active[::2]
        level += 1
    equal(
        flat(c.run("quantum-convolutional-network", {"label": 1, "features": size // 2 - 1}), [1, n - 1]),
        raw,
    )


def provider(name, ports, kind="unitary"):
    attrs = {"oracle_paradigm": kind}
    if kind == "block_encoding":
        attrs["be_alpha"] = 1
    return Builder(name, {key: Bits(width) for key, width in ports}, attributes=attrs)


def spectral(c, n, k):
    size = 1 << n
    basis_only(c.run("jordan-gradient-estimation"), (k % size + size * ((2 * k + 1) % size),))
    evolution = provider("Eigenphase", [("data", n)])
    evolution.global_phase(2 * pi * 2 / (2 ** (k + 1)))
    state = c.run("hhl-grid-linear-solver", {"rhs": 1}, {"positive_grid_evolution": evolution})
    equal(state.get((1, 0, 1), 0), 0.5)
    equal(state.get((1, 0, 0), 0), sqrt(3) / 2)
    v = evolve(np.array([1, 0]), Z, pi / 4)
    for j in range(k):
        v = evolve(evolve(v, X, pi / n), Z, pi / (j + 2))
    equal(vector(c.run("quantum-signal-processing"), 2), v)

    block = provider("Dilation", [("system", n), ("signal", 1)], "block_encoding")
    block.gate("ry", block["signal"], 0.7)
    state = c.run("singular-value-transformation", bindings={"block": block})
    v = np.array([np.exp(1j * pi / 4), 0])
    for j in range(k):
        v = evolve(v, Y, 0.7 * (-1) ** j)
        v *= np.exp(1j * pi / (j + 2) * np.array([1, -1]))
    equal([state.get((0, b), 0) for b in (0, 1)], v)
    left = provider("Flip", [("data", n)])
    left.x(left["data"][0])
    right = provider("Sign", [("data", n)])
    right.z(right["data"][0])
    state = c.run(
        "linear-combination-of-unitaries", bindings={"left_unitary": left, "right_unitary": right}
    )
    equal([state.get((x, 0), 0) for x in (0, 1)], [1 / (k + 1), k / (k + 1)])
    result = c.run("circulant-block-encoding", {"position": size - 1})
    equal([result.get((x, 0), 0) for x in (size - 1, 0)], [1 / (k + 1), k / (k + 1)])
    h = provider("Involution", [("data", n)])
    h.x(h["data"][0])
    result = c.run("truncated-taylor-simulation", bindings={"hamiltonian_involution": h})
    weights = np.array([1 - 0.5 / k**2, -1j / k])
    equal([result.get((x, 0), 0) for x in (0, 1)], weights / sum(abs(weights)))
    h = provider("GridTimeStep", [("data", n)])
    h.global_phase(pi / 4)
    basis_only(c.run("rodeo-eigenstate-filter", bindings={"time_step": h}), (0, 0))
    hx = pauli(n, {0: X})
    hz = pauli(n, {i: Z for i in range(n)})
    encoded = np.block([[hx + hz, hx - hz], [hx - hz, hx + hz]]) / 2
    walk = np.kron(Z, np.eye(size)) @ encoded
    equal(flat(c.run("hamiltonian-qubitization"), [n, 1]), np.linalg.matrix_power(walk, k)[:, 0])


def experiments(c, n, k):
    size = 1 << n
    had = np.array([[1, 1], [1, -1]]) / sqrt(2)
    rotations = [had, had @ np.diag([1, -1j]), I]
    rand = k % 2147483646 + 1
    setting = {}
    for i in range(n):
        rand = rand * 48271 % 2147483647
        setting[i] = rotations[rand % 3]
    equal(vector(c.run("local-pauli-shadows", {"data": size - 1}), size), pauli(n, setting)[:, -1])
    process = provider("ChoiUnitary", [("data", n)])
    process.x(process["data"][0])
    choi = np.zeros(size**2)
    for x in range(size):
        choi[x + (x ^ 1) * size] = 1 / sqrt(size)
    for i in range(2 * n):
        choi = pauli(2 * n, {i: rotations[(k - 1) // 3**i % 3]}) @ choi
    equal(flat(c.run("choi-process-tomography", bindings={"process": process}), [2 * n]), choi)

    prep = provider("CopyUnitary", [("data", n)])
    prep.x(prep["data"][0])
    res = c.run("bell-difference-sampling", bindings={"prepare_copy": prep})
    equal(
        [sum(abs(a) ** 2 for (d, _), a in res.items() if d == x) for x in range(size)],
        np.ones(size) / size,
    )
    copies = sum(1 << (n * i) for i in range(k + 1))
    basis_only(c.run("virtual-distillation", {"copies": copies}), (copies, 1))
    free = provider("Detuning", [("data", n)])
    for i in range(n):
        free.gate("phase", free["data"][i], 0.1 * (i + 1))
    res = c.run("hahn-spin-echo", bindings={"free_evolution": free})
    equal(abs(res[(0,)]), 1)
    basis_only(c.run("randomized-mirror-benchmark", {"data": size - 1}), (size - 1,))
    # Independent dense per-cycle Clifford+T/X/Y circuit for the XEB workload.
    v = np.eye(size, dtype=complex)[:, 0]
    for l in range(k):
        rand = (n + l) % 2147483646 + 1
        for i in range(n):
            rand = rand * 48271 % 2147483647
            if rand % 3 == 2:
                v = pauli(n, {i: np.diag([1, np.exp(1j * pi / 4)]) @ had}) @ v
            else:
                v = evolve(v, pauli(n, {i: [X, Y][rand % 3]}), pi / 2)
        for j in range(l % 2, n - 1, 2):
            v *= [(-1) ** (x >> j & x >> (j + 1) & 1) for x in range(size)]
    equal(vector(c.run("cross-entropy-benchmark"), size), v)
    coefficients = []
    rand = k % 2147483646 + 1
    for _ in range(n):
        rand = rand * 48271 % 2147483647
        coefficients.append(rand % 8)
    phases = []
    for x in range(size):
        a = sum(value * (x >> j & 1) for j, value in enumerate(coefficients))
        a += (x & (x >> 1)).bit_count() + 4 * (x & (x >> 1) & (x >> 2)).bit_count()
        phases.append(np.exp(1j * pi * a / 4) / sqrt(size))
    equal(vector(c.run("iqp-sampling"), size), pauli(n, {i: had for i in range(n)}) @ phases)
    res = c.run("ghz-phase-interferometry")
    equal(abs(res[(0,)]) ** 2, cos(n * k * pi / (2 * (2 * n + 1))) ** 2)


def check(folder, n, k):
    c = Cases(folder)
    for group in [arithmetic, preparation, dynamics, variational, spectral, experiments]:
        group(c, n, k)
    return c.checked
