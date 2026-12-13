"""Construct periodic and auxiliary blocks from the spin operators.

Only the optional auxiliary boundary JSON is external input. All coefficients
use Python integers, including an enclosure of a primitive 240th root of unity.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import product
from math import isqrt
import json
from pathlib import Path
import numpy as np

if not __debug__:
    raise RuntimeError("Do not use python -O")
U = 1 << 128
D = 1 << 50
K = F("4.76124821542906")
DIGEST = "913b8581113ed20bdfc757ab09877d3dd96d50064c1fcf6e6cb52c1e0bd7e457"


def exact(x):
    return x*U, x*U


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def scale(a, p, q=1):
    assert q > 0
    x, y = (a[0]*p, a[1]*p) if p >= 0 else (a[1]*p, a[0]*p)
    return x//q, -((-y)//q)


def mul(a, b):
    x, y = a
    z, t = b
    v = x*z, x*t, y*z, y*t
    return min(v)//U, -((-max(v))//U)


def sqroot(a):
    x, y = a
    assert 0 <= x <= y
    return isqrt(U*x), isqrt(U*y)+1


@cache
def root(n, d=1):
    assert n >= 0 and d > 0
    x = isqrt(n*U*U//d)
    return (x, x if x*x*d == n*U*U else x+1)


ZERO, ONE = exact(0), exact(1)
HALF = scale(ONE, 1, 2)


def grid(a):
    """Return one 2^-50 grid point and check that both ends are within 1 unit."""
    x, y = a
    z = ((x+y)*D+U)//(2*U)
    assert (z-1)*U <= x*D <= y*D <= (z+1)*U
    assert abs(z) <= 128*D
    return z


@cache
def phases():
    # cos(24°)=cos(60°-36°), cos(36°)=(1+sqrt(5))/4.
    c = scale(add(ONE, root(5)), 1, 4)
    s = sqroot(add(ONE, scale(mul(c, c), -1)))
    a = scale(add(c, mul(root(3), s)), 1, 2)
    for _ in range(4):
        a = sqroot(scale(add(ONE, a), 1, 2))
    b = sqroot(add(ONE, scale(mul(a, a), -1)))
    x, y = ONE, ZERO
    p = []
    for j in range(240):
        p.append((x, y))
        x, y = add(mul(x, a), scale(mul(y, b), -1)), add(mul(x, b), mul(y, a))
    assert x[0] <= U <= x[1] and y[0] <= 0 <= y[1]
    assert p[60][0][0] <= 0 <= p[60][0][1] and p[60][1][0] <= U <= p[60][1][1]
    return p


class Rows:
    """Sorted CSR. Require a Hermitian grid matrix, without copying a triangle."""
    def __init__(self):
        self.ptr = [0]
        self.indices, self.re, self.im = [], [], []

    def append(self, row):
        for k, (x, y) in sorted(row.items()):
            a, b = grid(x), grid(y)
            if a or b:
                self.indices.append(k)
                self.re.append(a)
                self.im.append(b)
        self.ptr.append(len(self.indices))

    def finish(self):
        n = len(self.ptr)-1
        assert 1 <= n <= 5000
        assert all(0 <= i < n for i in self.indices)
        p, i, a, b = [np.ascontiguousarray(v, dtype=t)
                      for v, t in [(self.ptr, np.int32), (self.indices, np.int32),
                                   (self.re, np.int64), (self.im, np.int64)]]
        assert len(a) == len(i) == len(b) == p[-1]
        from scipy.sparse import csr_matrix
        for w, sign in [(a, 1), (b, -1)]:
            h = csr_matrix((w, i, p), shape=(n, n))
            assert h.has_canonical_format and (h-sign*h.T).nnz == 0
        return p, i, a, b


def physical_orbits(m):
    """Enumerate every word in magnetization m, including short orbits."""
    assert -16 <= m <= 16
    ids, members = {}, []
    for w in product(range(5), repeat=8):
        if sum(w) != 16+m or w in ids:
            continue
        orbit = []
        for t in range(8):
            v = w[t:]+w[:t]
            if v in ids:
                break
            ids[v] = len(members), t
            orbit.append(v)
        assert 8 % len(orbit) == 0
        members.append(orbit)
    counts = [1]
    for _ in range(8):
        counts = [sum(counts[max(0, x-4):x+1]) for x in range(len(counts)+4)]
    assert len(ids) == counts[16+m]
    lengths = [len(o) for o in members]
    vertices = []
    for orbit in members:
        u = orbit[0]
        diagonal = sum((u[r]-2)*(u[r-1]-2) for r in range(8))
        terms = Counter()
        # Use the literal Fourier sum over ALL words of the source orbit.
        # Each move carries 1/sqrt(d_source*d_target) before collecting.
        for s, w in enumerate(orbit):
            for left in range(8):
                right = (left+1) % 8
                for x, y, sense in ((left, right, 1), (right, left, -1)):
                    a, b = w[x], w[y]
                    if a < 4 and b:
                        v = list(w)
                        v[x], v[y] = a+1, b-1
                        dest, t = ids[tuple(v)]
                        norm = 4*len(orbit)*lengths[dest]
                        sq = (4-a)*(a+1)*b*(5-b)
                        terms[dest, (t-s) % 8, sense, sq, norm] += 1
        vertices.append((diagonal, list(terms.items())))
    return lengths, vertices


@cache
def hop(power, sq, norm, count):
    x, y = phases()[power]
    v = scale(root(sq, norm), -count)
    return mul(x, v), mul(y, v)


def ring(orbits, angle, k):
    periods, vertices = orbits
    selected = [x for x, d in enumerate(periods) if d*k % 8 == 0]
    key = {x: j for j, x in enumerate(selected)}
    rows = Rows()
    for src in selected:
        diag, moves = vertices[src]
        row = {key[src]: (exact(diag), ZERO)}
        for (dest, winding, sign, num, den), cnt in moves:
            if dest not in key:
                continue
            # Write the conjugate of <dest|H|src> in row src.
            power = -(30*k*winding + sign*angle) % 240
            a, b = hop(power, num, den, cnt)
            j = key[dest]
            x, y = row.get(j, (ZERO, ZERO))
            row[j] = add(x, a), add(y, b)
        rows.append(row)
    return rows.finish()


def triangle(i, j, spin):
    return abs(i-j) <= spin <= i+j


@cache
def highest(i, j, spin):
    """Highest weight by vanishing of total raising. Squares are rational."""
    assert triangle(i, j, spin)
    sq = {i: F(1)}
    for m in range(i, spin-j, -1):
        n = spin-m
        sq[m-1] = sq[m]*F((j-n)*(j+n+1), (i+m)*(i-m+1))
    norm = sum(sq.values())
    out = {}
    for m, u in sq.items():
        x = u/norm
        out[m] = scale(root(x.numerator, x.denominator), (-1)**(i-m))
    return out


@cache
def cz(i, k, m):
    if abs(m) > min(i, k) or abs(i-k) > 1:
        return ZERO
    return exact(m) if i == k else root(max(i, k)**2 - m*m)


@cache
def cp(i, k, m):
    # <i,m+1|C^+|k,m> without the reduced coefficient.
    if abs(m) > k or abs(m+1) > i or abs(i-k) > 1:
        return ZERO
    if i == k:
        return root((k-m)*(k+m+1))
    if i == k+1:
        return scale(root((k+m+1)*(k+m+2)), -1)
    return root((k-m)*(k-m-1))


def test_vector():
    # Check the closed form against [C^z,S^+] and the vector commutators,
    # including weights outside the two spaces (where entries vanish).
    def verify(*terms):
        v = ZERO
        for term in terms:
            v = add(v, term)
        assert -1000 <= v[0] <= 0 <= v[1] <= 1000

    for k in range(8):
        for i in range(max(0, k-1), min(7, k+1)+1):
            for m in range(-9, 10):
                verify(cp(i, k, m), mul(cp(i, i, m), cz(i, k, m)),
                       scale(mul(cz(i, k, m+1), cp(k, k, m)), -1))
                verify(mul(cp(i, i, m+1), cp(i, k, m)),
                       scale(mul(cp(i, k, m+1), cp(k, k, m)), -1))
                verify(mul(cp(i, k, m-1), cp(k, k, m-1)),
                       scale(mul(cp(i, i, m), cp(i, k, m)), -1),
                       scale(cz(i, k, m), -2))


@cache
def contracted(i, j, k, l, spin):
    """<ij;spin,spin | C.C | kl;spin,spin> per unit reduced entries."""
    left = highest(i, j, spin)
    total = ZERO
    for m, v in highest(k, l, spin).items():
        n = spin-m
        terms = [(m, mul(cz(i, k, m), cz(j, l, n))),
                 (m+1, scale(mul(cp(i, k, m), cp(l, j, n-1)), 1, 2)),
                 (m-1, scale(mul(cp(k, i, m-1), cp(j, l, n)), 1, 2))]
        for target, value in terms:
            if target in left:
                total = add(total, mul(mul(v, left[target]), value))
    return total


@cache
def terminal(a, j, k):
    """Reduced terminal spin after growing one side by a physical spin.

    For j=k use the highest diagonal matrix element of S^z. Otherwise
    use S^+ between adjacent highest vectors, avoiding all lower weights.
    """
    if abs(j-k) > 1 or j+k == 0:
        return ZERO
    if j > k:
        return terminal(a, k, j)
    lo = highest(a, 2, j)
    hi = highest(a, 2, k)
    t = ZERO
    for m, v in lo.items():
        n = j-m
        if m in hi:
            u = mul(v, hi[m])
            if j == k:
                t = add(t, scale(u, n, j))
            else:
                t = add(t, mul(u, cp(2, 2, n)))
    if j == k:
        return t
    return scale(mul(t, root(1, (2*j+1)*(2*j+2))), -1)


def read_boundary(path):
    raw = Path(path).read_bytes().replace(b"\r\n", b"\n")
    assert sha256(raw).hexdigest() == DIGEST
    o = json.loads(raw)
    js = o["virtual_spins"]
    assert Counter(js) == dict(enumerate([4, 6, 7, 6, 3, 1]))
    assert sum(2*j+1 for j in js) == 137 and o["scale"] == 10**10
    arrays = []
    for key in ["q", "c"]:
        table = {}
        for a, b, q in o[key]:
            assert 0 <= a <= b < len(js) and (a, b) not in table
            assert isinstance(q, int) and abs(js[a]-js[b]) <= int(key == "c")
            table[a, b] = table[b, a] = scale(ONE, q, o["scale"])
        arrays.append(table)
    return js, *arrays


def side(data, grown):
    js, q, c = data
    cells = [(a, j) for a, x in enumerate(js)
             for j in (range(abs(x-2), x+3) if grown else [x])]
    assert sum(2*j+1 for _, j in cells) == 137*(5 if grown else 1)
    internal, vector = {}, {}
    for source in cells:
        a, k = source
        hs, vs = [], []
        for target in cells:
            b, i = target
            if k == i:
                v = q.get((b, a), ZERO)
                if grown and (b, a) in c:
                    v = add(v, mul(c[b, a], contracted(js[b], 2, js[a], 2, k)))
                if v != ZERO:
                    hs.append((target, v))
            if grown:
                if a == b and abs(i-k) <= 1 and i+k > 0:
                    vs.append((target, terminal(js[a], i, k)))
            elif (b, a) in c:
                vs.append((target, c[b, a]))
        internal[source], vector[source] = hs, vs
    return cells, internal, vector


def auxiliary(sides, count, spin, parity):
    assert count in (0, 1, 2) and parity in ((0,) if count == 1 else (-1, 1))
    left, lh, lv = sides[int(count >= 1)]
    right, rh, rv = sides[int(count == 2)]
    vectors, coordinates = [], {}
    halfroot = root(1, 2)
    for a, b in product(left, right):
        i, j = a[1], b[1]
        if not triangle(i, j, spin):
            continue
        w = parity*(-1)**(i+j-spin)
        if parity and (a > b or (a == b and w == -1)):
            continue
        terms = [(a, b, ONE)] if not parity or a == b else [
            (a, b, halfroot), (b, a, scale(halfroot, w))]
        for x, y, coeff in terms:
            assert (x, y) not in coordinates
            coordinates[x, y] = len(vectors), coeff
        vectors.append(terms)
    if not vectors:
        return None
    shift = F("4.7612")+count*K
    shift = scale(ONE, shift.numerator, shift.denominator)
    rows = Rows()
    for number, sources in enumerate(vectors):
        # Evaluate both parity sums explicitly, projecting every raw edge.
        row = {number: shift}
        for a, b, ket in sources:
            def emit(x, y, value):
                if (x, y) in coordinates:
                    target, bra = coordinates[x, y]
                    term = mul(mul(ket, bra), value)
                    row[target] = add(row.get(target, ZERO), term)

            for x, v in lh[a]:
                emit(x, b, v)
            for y, v in rh[b]:
                emit(a, y, v)
            for (x, v), (y, u) in product(lv[a], rv[b]):
                if (x, y) in coordinates:
                    amp = contracted(x[1], y[1], a[1], b[1], spin)
                    emit(x, y, mul(mul(v, u), amp))
        rows.append({j: (v, ZERO) for j, v in row.items()})
    return rows.finish()
