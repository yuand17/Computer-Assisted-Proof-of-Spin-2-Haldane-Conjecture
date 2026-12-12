"""Exact all-even-length energy bound from a finite auxiliary quantum channel.

Input: the integer D=295 tensor supplied by LionSR/CertifiedGaps.
Uses Python integers for every accepting comparison. NumPy's object dtype is
only used for small matrix products. Run with the JSON path as sole argument.
"""

import argparse
import hashlib
import json
import math
from collections import Counter
from fractions import Fraction
from functools import cache
from pathlib import Path

import numpy as np


def zeros(shape):
    return np.zeros(shape, dtype=object)


@cache
def intertwiner(j, k):
    """Integer binomial-gauge spin-2 tensor in Hom(V_k,V_j)."""
    valid = lambda a, b: abs(a - b) <= 2 <= a + b
    assert valid(j, k)
    rows, cols = 2 * j + 1, 2 * k + 1
    highest = zeros((rows, cols))
    pairs = [(c + j - k + 2, c) for c in range(cols)
             if 0 <= c + j - k + 2 < rows]
    highest[pairs[0]] = Fraction(1)
    for (r, c), next_pair in zip(pairs, pairs[1:]):
        highest[next_pair] = highest[r, c] * Fraction(2 * j - r, 2 * k - c)
    terms = [highest]
    for m in (2, 1, 0, -1):
        prev = terms[-1]
        nxt = zeros(prev.shape)
        for r in range(rows):
            for c in range(cols):
                row_term = (r + 1) * prev[r + 1, c] if r + 1 < rows else 0
                col_term = c * prev[r, c - 1] if c else 0
                nxt[r, c] = Fraction(row_term - col_term, 2 + m)
        terms.append(nxt)
    den = math.lcm(*(Fraction(a).denominator for term in terms for a in term.flat))
    terms = [np.vectorize(lambda a: int(a * den), otypes=[object])(term)
             for term in reversed(terms)]
    gcd = math.gcd(*(abs(a) for term in terms for a in term.flat))
    return [term // gcd for term in terms]


WEIGHTS = tuple(math.comb(4, i) for i in range(5))


def reduced_tensor(data):
    spins = data["virtual_spins"]
    params = iter(map(int, data["integer_parameters"]))
    dims = dict(sorted(Counter(spins).items()))
    blocks = {(j, k): zeros((dj, dk)) for j, dj in dims.items()
              for k, dk in dims.items() if abs(j - k) <= 2 <= j + k}
    multiplicity_index = [spins[:a].count(j) for a, j in enumerate(spins)]
    for a, j in enumerate(spins):
        for b, k in enumerate(spins):
            if (j, k) in blocks:
                blocks[j, k][multiplicity_index[a], multiplicity_index[b]] = next(params)
    assert next(params, None) is None
    return dims, blocks


def scalar_channels(dims, blocks):
    transfer = {}
    energy = {}
    for j, k in blocks:
        p = intertwiner(j, k)
        transfer[j, k] = sum(WEIGHTS[m] * p[m][0, c] ** 2 * math.comb(2 * k, c)
                             for m in range(5) for c in range(2 * k + 1))
    for j in dims:
        for l in dims:
            mids = [k for k in dims if (j, k) in blocks and (k, l) in blocks]
            if not mids:
                continue
            paths = [blocks[j, k] @ blocks[k, l] for k in mids]
            # Only the lowest magnetic row of the left multiplet is needed.
            data = zeros((len(mids), 5, 5, 2 * l + 1))
            for i, k in enumerate(mids):
                for a, am in enumerate(intertwiner(j, k)):
                    for b, bm in enumerate(intertwiner(k, l)):
                        data[i, a, b, :] = am[0] @ bm
            coeff = zeros((len(mids), len(mids)))
            for c in range(2 * l + 1):
                weight = math.comb(2 * l, c)
                for a in range(5):
                    for b in range(5):
                        u = data[:, a, b, c]
                        hdiag = (a - 2) * (b - 2)
                        coeff += weight * WEIGHTS[a] * WEIGHTS[b] * hdiag * np.outer(u, u)
                        if a == 4 or b == 0:
                            continue
                        v = data[:, a + 1, b - 1, c]
                        twice = WEIGHTS[a] * WEIGHTS[b] * (4 - a) * b
                        assert twice % 2 == 0
                        coeff += weight * (twice // 2) * (np.outer(u, v) + np.outer(v, u))
            energy[j, l] = paths, coeff
    return transfer, energy


def apply_transfer(dims, blocks, coeff, value, adjoint=False):
    result = {j: zeros((d, d)) for j, d in dims.items()}
    for (j, k), x in blocks.items():
        if adjoint:
            result[k] += coeff[j, k] * (x.T @ value[j] @ x)
        else:
            result[j] += coeff[j, k] * (x @ value[k] @ x.T)
    return result


def sym_round_ratio(matrix, scale, denominator):
    return (2 * scale * matrix + denominator) // (2 * denominator)


def approximate_pair(dims, blocks, coeff, iterations):
    scale = 10 ** 50
    out = []
    for adjoint in (False, True):
        value = {j: scale * np.eye(d, dtype=object) for j, d in dims.items()}
        for _ in range(iterations):
            step = apply_transfer(dims, blocks, coeff, value, adjoint)
            denominator = max(max(abs(a) for a in mat.flat) for mat in step.values())
            value = {j: sym_round_ratio(mat, scale, denominator) for j, mat in step.items()}
        out.append(value)
    return tuple(out)


def positive_definite(matrix):
    """Fraction-free symmetric elimination, with positive leading minors."""
    assert np.array_equal(matrix, matrix.T)
    a = matrix.copy()
    previous = 1
    while len(a):
        pivot = a[0, 0]
        if pivot <= 0:
            return False
        sub = pivot * a[1:, 1:] - np.outer(a[1:, 0], a[0, 1:])
        assert all(v % previous == 0 for v in sub.flat)
        a = sub // previous
        previous = pivot
    return True


def scalar_product(a, b):
    return sum(np.sum(a[j] * b[j]) for j in a)


def certify(data, iterations):
    dims, blocks = reduced_tensor(data)
    coeff, energy = scalar_channels(dims, blocks)
    right, left = approximate_pair(dims, blocks, coeff, iterations)
    tr = apply_transfer(dims, blocks, coeff, right)
    tl = apply_transfer(dims, blocks, coeff, left, adjoint=True)
    norm = scalar_product(left, right)
    assert scalar_product(left, tr) == scalar_product(tl, right)
    assert all(positive_definite(m) for value in (right, left) for m in value.values())
    rayleigh = Fraction(scalar_product(left, tr), norm)
    for power in range(20, 2, -1):
        s = rayleigh * (1 + Fraction(1, 10 ** power))
        a, b = s.numerator, s.denominator
        if all(positive_definite(a * v[j] - b * tv[j])
               for v, tv in ((right, tr), (left, tl)) for j in dims):
            break
    else:
        raise ArithmeticError("Could not verify the two defect inequalities.")
    observable = {j: zeros((d, d)) for j, d in dims.items()}
    for (j, l), (paths, angular) in energy.items():
        for i, x in enumerate(paths):
            for k, y in enumerate(paths):
                observable[j] += angular[i, k] * (x @ right[l] @ y.T)
    result = Fraction(scalar_product(left, observable), norm) / s ** 2
    decimal_scale = 10 ** 14
    upper = -((-result * decimal_scale) // 1)  # ceil, including for negative energies
    assert result <= Fraction(upper, decimal_scale)
    return {
        "bond_dimension": sum((2 * j + 1) * d for j, d in dims.items()),
        "iterations": iterations,
        "positive_defects_checked": True,
        "reset_probability": str(1 - rayleigh / s),
        "energy_upper_numerator": upper,
        "energy_upper_denominator": decimal_scale,
        "energy_upper_display": upper / decimal_scale,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tensor_json", type=Path)
    parser.add_argument("--iterations", type=int, default=500)
    args = parser.parse_args()
    raw = args.tensor_json.read_bytes()
    output = certify(json.loads(raw), args.iterations)
    output["input_sha256"] = hashlib.sha256(raw).hexdigest()
    print(json.dumps(output, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
