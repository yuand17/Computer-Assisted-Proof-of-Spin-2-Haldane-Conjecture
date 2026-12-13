"""296-site certificate for the full periodic spin-two Heisenberg gap.

With assertions enabled, run python -I run.py. The only input data are
trial coefficients in PACK and heat(). See README.md for the reduction,
the floating-point model and the correspondence with the checks.
"""

# Angular blocks of the periodic trial transfer. See the note for conventions.
import os

for k in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[k] = "1"
if not __debug__:
    raise RuntimeError("enable assertions")
import time
import sys
import math
import zlib
import base64
import json
from math import comb, perm, isqrt
from functools import cache
from fractions import Fraction as F
import numpy as np

assert sys.float_info.radix == 2 and sys.float_info.mant_dig == 53
assert np.finfo(np.float64).eps == 2.0**-52 and sys.float_info.rounds == 1
np.seterr(over="raise", invalid="raise", divide="raise")


def log(*a):
    print(*a, file=sys.stderr, flush=True)


def tri(i, j, k):
    return abs(i - j) <= k <= i + j


@cache
def form(i, k):
    t = 2 + k - i
    assert tri(i, k, 2)
    c = {
        (a, b): sum(
            (-1) ** v
            * comb(t, v)
            * perm(a, t - v)
            * perm(4 - a, v)
            * perm(b, v)
            * perm(2 * k - b, t - v)
            for v in range(t + 1)
        )
        for a in range(5)
        for b in range(2 * k + 1)
    }
    d = sum(comb(4, a) * comb(2 * k, b) * v * v for (a, b), v in c.items() if a + b == t)
    return c, d


@cache
def hs(i, j, s):
    return sum(
        F(comb(i + j - s, j + q) ** 2, comb(2 * i, i + q + s) * comb(2 * j, j + q))
        for q in range(-j, i - s + 1)
    )


@cache
def coeff(s, i, j, k, l):
    # coefficient acting on b_ik X_kl b_jl^T (b is not divided by sqrt(2i+1))
    a, u = form(i, k)
    b, v = form(j, l)
    c = 0
    for m in range(5):
        q = 2 - j - m
        if -l <= q <= k - s:
            c += comb(4, m) * comb(k + l - s, l + q) * a[m, k + q + s] * b[m, l + q]
    r = hs(i, j, s) / hs(k, l, s) / (u * v * (2 * i + 1) * (2 * j + 1))
    return c * abs(c) * r


def root(r, p=90):
    if r < 0:
        return -root(-r, p)
    return isqrt((r.numerator << (2 * p)) // r.denominator)


@cache
def ang(s, i, j, k, l):
    x = coeff(s, i, j, k, l)
    assert x == 0 or F(1, 10**18) <= abs(x) <= 1
    return root(x) * 2.0**-90


def dot(x, y):
    return np.einsum("ij,ij->j", x, y)


class Tensor:
    def __init__(self, d, b, bits):
        self.d = d
        self.z = b
        self.bits = bits
        self.b = {p: a * 2.0 ** (-bits) for p, a in b.items()}
        self.g = {}
        for i, n in d.items():
            t = sum(a.astype(object) @ a.T.astype(object) for (j, k), a in b.items() if j == i)
            self.g[i] = (
                np.array([1 + sum(abs(x) for x in r) * 2**38 // ((2 * i + 1) << (2 * bits)) for r in t])
                * 2.0**-38
            )
        assert max(max(v) for v in self.g.values()) < 2
        assert all(
            abs(x).max() <= 2 ** (bits + 3) and np.array_equal(x.T, (-1) ** (i + j) * b[j, i])
            for (i, j), x in b.items()
        )
        assert bits == 19 and all(abs(x).max() <= 2**20 for x in b.values())
        assert len(d) <= 12 and max(d.values()) <= 65
        # Upper bounds on squared singular norms. b b^t is exact.
        self.mu = {}
        for key, x in self.b.items():
            h = x @ x.T
            u = float(np.linalg.eigvalsh(h)[-1] + 0.00002)
            G = u * np.eye(len(h)) - h
            l = np.linalg.cholesky(G)
            assert 0 < u < 32 and np.linalg.norm(l) < 50 and np.linalg.norm(G - l @ l.T) < 1e-7
            self.mu[key] = u + 0.000001
        self.maps = {}

    def get(self, s, e):
        if (s, e) not in self.maps:
            self.maps[s, e] = Channel(self, s, e)
        return self.maps[s, e]


class Channel:
    def __init__(self, t, s, e):
        d = t.d
        self.s, self.e, self.t = s, e, t
        self.loc = {}
        g = []
        a = 0
        for i in d:
            for j in range(i, len(d)):
                if not tri(i, j, s):
                    continue
                u, v = np.indices((d[i], d[j])).reshape(2, -1)
                if i == j:
                    f = u <= v if e == (-1) ** s else u < v
                    u, v = u[f], v[f]
                if not len(u):
                    continue
                off = (u != v) | (i != j)
                self.loc[i, j] = (slice(a, a + len(u)), u, v, off)
                a += len(u)
                g.extend(t.g[i][u] * t.g[j][v])
        self.n = a
        self.D = np.sqrt(g) + 1e-12
        keys = set(self.loc) | {(j, i) for i, j in self.loc}
        self.keys = sorted(keys)
        self.beta = (
            math.sqrt(
                sum(
                    ang(s, i, j, k, l) ** 2 * t.mu[i, k] * t.mu[j, l]
                    for i, j in keys
                    for k, l in keys
                    if (i, k) in t.b and (j, l) in t.b
                )
            )
            + 0.00001
        )
        # Certify the majorant independently of the floating-point square root.
        # coeff returns a signed square. The stored leg bounds are exact dyadics.
        exact_sum = sum(
            abs(coeff(s, i, j, k, l)) * F(t.mu[i, k]) * F(t.mu[j, l])
            for i, j in keys
            for k, l in keys
            if (i, k) in t.b and (j, l) in t.b
        )
        assert 0 < self.beta < 4 and F(self.beta)**2 >= exact_sum and self.n <= 40000

    def unpack(self, X):
        r = X.shape[1]
        d = self.t.d
        L = {p: np.empty((r, d[p[0]], d[p[1]])) for p in self.keys}
        for (i, j), (sl, u, v, f) in self.loc.items():
            if i == j:
                L[i, j].fill(0)
            a = X[sl] / np.where(f[:, None], math.sqrt(2.0), 1.0)
            L[i, j][:, u, v] = a.T
            L[j, i][:, v, u] = (self.e * (-1) ** (i + j - self.s)) * a.T
        return L

    def mat(self, X, fine=False):
        def split(a, z):
            if not fine:
                return a @ z
            h = np.ldexp(
                np.ones((len(z), 1, 1)), 25 - np.frexp(np.max(np.abs(z), axis=(1, 2)))[1][:, None, None]
            )
            assert np.isfinite(h).all()
            y = np.rint(h * z) / h
            return (a @ y) + (a @ (z - y))

        L = self.unpack(X)
        b = self.t.b
        F = {}
        ans = np.empty_like(X)
        r = X.shape[1]
        d = self.t.d
        for (i, j), (sl, u, v, o) in self.loc.items():
            R = np.zeros((r, d[i], d[j]))
            for k in d:
                if (i, k) not in b:
                    continue
                Y = 0
                for l in d:
                    if (k, l) in L and (j, l) in b:
                        key = k, l, j
                        if key not in F:
                            F[key] = split(b[j, l], L[k, l].swapaxes(-2, -1)).swapaxes(-2, -1)
                        p = ang(self.s, i, j, k, l)
                        if p:
                            Y = Y + p * F[key]
                if type(Y) != int:
                    R += split(b[i, k], Y)
            ans[sl] = R[:, u, v].T * np.where(o[:, None], math.sqrt(2.0), 1.0)
        return ans

    def panel(self, indices):
        sel = {}
        for key, (sl, u, v, f) in self.loc.items():
            a = np.searchsorted(indices, [sl.start, sl.stop])
            if a[0] == a[1]:
                continue
            ix = indices[a[0] : a[1]] - sl.start
            sel[key] = (slice(*a), u[ix, None], v[ix, None], np.where(f[ix, None], math.sqrt(2.0), 1.0))
        b = self.t.b
        T = np.zeros((len(indices), self.n))
        for (i, j), (rows, u, v, w) in sel.items():
            for (k, l), (sl, p, q, f) in self.loc.items():
                z = T[rows, sl]
                if (i, k) in b and (j, l) in b:
                    z[:] = ang(self.s, i, j, k, l) * b[i, k][u, p] * b[j, l][v, q]
                if (i, l) in b and (j, k) in b:
                    z += (
                        self.e
                        * (-1) ** (k + l - self.s)
                        * ang(self.s, i, j, l, k)
                        * b[i, l][u, q]
                        * b[j, k][v, p]
                        * f
                    )
                z *= w / np.where(f, math.sqrt(2.0), 1.0)
        return T


def ten():
    # Positive comparison in the signed ten-site sector after a diagonal similarity.
    def orbit(x):
        r = x
        a = np.minimum(r, 5**10 - 1 - r)
        y = np.zeros_like(x)
        for _ in range(10):
            y = y * 5 + r % 5
            r = r // 5 + 5**9 * (r % 5)
            a = np.minimum(a, np.minimum(r, 5**10 - 1 - r))
        for _ in range(10):
            a = np.minimum(a, np.minimum(y, 5**10 - 1 - y))
            y = y // 5 + 5**9 * (y % 5)
        return a

    x = np.arange(3125, dtype=np.int64)
    w = sum(x // (5**j) % 5 for j in range(5))
    u = np.concatenate([(x[w == i, None] * 3125 + x[w == 20 - i]).ravel() for i in range(21)])
    r = np.sort(u[u == orbit(u)])
    n = len(r)
    assert len(u) == 856945 and n == 22159
    cols = np.empty((n, 21), np.int64)
    a = np.zeros_like(cols)
    cols[:, 0] = np.arange(n)
    a[:, 0] = 80
    for j in range(10):
        h, k = 5**j, 5 ** ((j + 1) % 10)
        x, y = r // h % 5, r // k % 5
        a[:, 0] -= 2 * (x - 2) * (y - 2)
        for i, t, f in [(2 * j + 1, 1, (4 - x) * y), (2 * j + 2, -1, x * (4 - y))]:
            a[:, i] = f
            v = orbit(r + t * (h - k) * (f > 0))
            cols[:, i] = np.searchsorted(r, v)
            assert np.array_equal(r[cols[:, i]], v)
    assert a.min() >= 0 and max(a.sum(1)) <= 480
    # Each integer update rounds down. Only the positive vector and last test matter.
    B = 2**44
    h = np.full(n, 2**27, np.int64)
    l = np.zeros_like(h)
    for step in range(1, 501):
        assert 0 <= h.min() and h.max() < B and 0 <= l.min() and l.max() < B
        a1 = np.einsum("ij,ij->i", a, h[cols])
        a2 = np.einsum("ij,ij->i", a, l[cols])
        if step % 10 == 0 and np.all((h != 0) | (l != 0)):
            if np.all(1759 * h - 10 * a1 + ((1759 * l - 10 * a2) // B) >= 0):
                log("10-site lower bound -47.95 checked at iteration", step)
                return F(-959, 20)
        z = ((a1 % 176) * B + a2) // 176
        h = a1 // 176 + z // B
        l = z % B
    raise ArithmeticError("positive comparison failed")


def ritz(c, tol=0.83, limit=184):
    # Untrusted, fully reorthogonalized Lanczos. Only verified columns are used.
    n = c.n
    h = min(limit, n)
    X = np.empty((h + 1, n))
    H = np.zeros((h, h))
    X[0] = np.random.default_rng(7654).standard_normal(n)
    X[0] /= np.linalg.norm(X[0])
    for k in range(h):
        y = c.mat(X[k, :, None]).ravel()
        if k:
            y -= H[k, k - 1] * X[k - 1]
        H[k, k] = X[k] @ y
        y -= H[k, k] * X[k]
        V = X[: k + 1]
        for _ in range(2):
            y -= (V @ y) @ V
        g = np.linalg.norm(y)
        if (k + 1) % 8 == 0 and k >= 23 or k == h - 1 or g == 0:
            v, Z = np.linalg.eigh(H[: k + 1, : k + 1])
            r = np.abs(Z[-1]) * g
            if k == h - 1 or g == 0 or max(r[np.abs(v) > tol], default=0) < 1e-14:
                I = np.flatnonzero((r < 1e-9) & (abs(v) > tol - 0.035))
                if k == h - 1:
                    assert max(r[np.abs(v) > tol], default=0) < 1e-10
                j = I[np.argsort(-abs(v[I]))]
                return v[j], (V.T @ Z[:, j]), k + 1
        H[k, k + 1] = H[k + 1, k] = g
        X[k + 1] = y / g


# Frobenius balls for the eigenvalue count. Scale inflation covers rounding
# in the scalar radius calculation, including Frobenius norms.
def fn(x):
    return float(np.linalg.norm(x)) * 1.000001 + 1e-100


class Ball:
    def __init__(self, x, e=0.0):
        self.x = x
        self.e = float(e) * 1.000001 + 1e-100
        self.n = fn(x)
        assert x.dtype == np.float64 and x.size <= 2**27 and max(x.shape) <= 40000
        assert self.n < 1e6 and self.e < 10

    @property
    def T(self):
        return Ball(self.x.T, self.e)

    def __neg__(self):
        return Ball(-self.x, self.e)

    def __add__(self, y):
        assert self.x.shape == y.x.shape
        return Ball(self.x + y.x, self.e + y.e + 2e-16 * (self.n + y.n))

    def __sub__(self, y):
        return self + (-y)

    def __matmul__(self, y):
        k = self.x.shape[1]
        return Ball(self.x @ y.x, self.e * (y.n + y.e) + self.n * (y.e + 3e-16 * k * y.n))

    def times(self, v):
        # Exact reference scale within 1e-13 of v, acting on rows
        return Ball(self.x * v[:, None], (max(abs(v)) + 0.00001) * self.e + 2e-13 * self.n)


def positive(M, r):
    # Count negative directions by adding a positive matrix of rank <=r.
    if r:
        w, U = np.linalg.eigh(M.x)
        assert w[0] > -5
        U = Ball(3 * U[:, :r])
        M = M + U @ U.T
    margin = max(4 * M.e, 0.00001)
    N = M - Ball(margin * np.eye(len(M.x)))
    U = Ball(np.linalg.cholesky(N.x))
    E = N - U @ U.T
    assert E.n + E.e < margin, (r, margin, E.n, E.e)
    return margin


def count(c, X, v, q, p):
    # q is the exact real number represented by this floating-point value.
    if max(c.D, default=0) < q:
        return 0
    lo = np.flatnonzero(c.D > p)
    hi = np.flatnonzero(c.D <= p)
    m = len(lo)
    Y = c.panel(lo)
    A = Ball(Y[:, lo], 2e-14 * m)
    I = Ball(q * np.eye(m))
    if len(hi):
        B = Ball(np.ascontiguousarray(Y[:, hi]), 2e-14 * math.sqrt(Y.size))
        del Y
        d = q - c.D[hi]
        assert min(d) > 0.081
        Z = Ball(B.x / np.sqrt(d), 4 * B.e + 1e-13 * B.n)
        I = I - Z @ Z.T
        del Z
    for sign in [1, -1]:
        r = int(sum(sign * v > q))
        M = I - A if sign == 1 else I + A
        if len(hi):
            a, U = np.linalg.eigh(M.x)
            if len(a) > r and a[r] < 0.0002:
                # Any V and L are allowed. Construct proposals in ordinary precision.
                R = sign * (B.x.T @ U[:, a < 0.009])

                def hop(z):
                    full = np.zeros((c.n, z.shape[1]))
                    full[hi] = z
                    return sign * c.mat(full)[hi]

                V = R / q
                for _ in range(9):
                    V = (R + hop(V)) / q
                V = Ball(V)
                E = V.times(c.D[hi]) - Ball(hop(V.x), 3e-12 * V.n)
                Y = E.times(1 / d)
                G = V.T @ E + E.T @ Y
                W = B @ Y
                L = Ball(np.linalg.solve(G.x, W.x.T))
                H = W @ L
                M = M + H + H.T - L.T @ (G @ L)
        positive(M, r)
    return m


def find(c, q, p):
    if not c.n or max(c.D) < q:
        return np.empty(0), np.zeros((c.n, 0)), 0
    if p == 0:
        val, X = np.linalg.eigh(c.panel(np.arange(c.n)))
        J = np.argsort(-abs(val))
        v, X = val[J], X[:, J]
    else:
        v, X, _ = ritz(c, q - 0.008, 262)
    m = count(c, X, v, q, p)
    keep = abs(v) > q
    return v[keep], np.ascontiguousarray(X[:, keep]), m


K = F(4761248216, 1000000000)


# Columnwise Euclidean balls. A row of scalars is represented by a 1-d array.
def norm(x):
    if x.ndim == 1:
        return np.abs(x)
    return np.sqrt(dot(x, x)) * 1.000001 + 1e-100


class Col:
    def __init__(self, x, e=0.0):
        self.x = x
        self.n = norm(x)
        self.e = e * 1.000001 + 1e-100
        assert np.max(self.n + self.e) < 1e20

    def __neg__(self):
        return Col(-self.x, self.e)

    def __add__(self, y):
        if type(y) == int and y == 0:
            return self
        assert self.x.shape == y.x.shape
        return Col(self.x + y.x, self.e + y.e + 1.2e-16 * (self.n + y.n))

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def scale(self, z, a=0.0):
        return Col(self.x * z, self.e * (abs(z) + a) + self.n * (a + 1.2e-16 * abs(z)))

    def take(self, j):
        return Col(self.x[..., j], np.broadcast_to(self.e, self.n.shape)[j])

    def ip(self, y):
        assert self.x.shape == y.x.shape
        z = self.x * y.x
        # Explicit short reductions, at most ceil(log2(n)) additions per path.
        while len(z) > 1:
            m = (len(z) + 1) // 2
            z[: len(z) - m] += z[m:]
            z = z[:m]
        return Col(z[0], self.e * (y.n + y.e) + self.n * (y.e + 2.1e-15 * y.n))


def act(c, X, fine):
    # Used subject to the separately checked bound ||T|| < 1.01.
    a = c.beta * (3.2e-15 if fine else 4.0e-13)
    return Col(c.mat(X.x, fine), 1.01 * X.e + a * X.n)


def factor(s, t):
    return s * (s + 1) if s == t else (s + 1) * (2 * s + 3) if t > s else s * (2 * s - 1)


@cache
def jamp(s, t, i, j):
    # forward map s -> t, with magnetic factor absorbed
    if s == t:
        x = i * (i + 1) - j * (j + 1)
        z = F(x * abs(x), 4 * s * (s + 1))
    else:
        u = max(s, t)
        z = -F(
            factor(s, t) * ((i + j + 1) ** 2 - u * u) * (u * u - (i - j) ** 2),
            4 * u * u * (4 * u * u - 1),
        )
    return root(z) * 2.0**-90


def z2(i, j, m):
    if abs(m) > min(i, j):
        return 0
    return m * abs(m) if i == j else max(i, j) ** 2 - m * m


def p2(i, j, m):
    if abs(m) > j or abs(m + 1) > i:
        return 0
    if i == j:
        return (i - m) * (i + m + 1)
    if i > j:
        return -(j + 1 + m) * (j + 2 + m)
    return (j - m) * (j - m - 1)


@cache
def cross(s, t, l, u):
    m = s if s == t else 0
    r = F(factor(s, t), z2(s, t, m) * factor(t, u) * factor(s, l) * factor(l, u))
    a = z2(s, l, m) * z2(l, u, m) * z2(u, t, m)
    b = p2(s, l, m - 1) * z2(l, u, m - 1) * p2(t, u, m - 1)
    d = p2(l, s, m) * z2(l, u, m + 1) * p2(u, t, m)
    z = (root(a * r) + root(b * r / 4) + root(d * r / 4)) * 2.0**-90
    assert abs(z) < 1.001
    return z


@cache
def links(c):
    out = {}
    for t in range(max(0, c.s - 1), c.s + 2):
        if c.s == t == 0:
            continue
        h = c.t.get(t, -c.e)
        ix = []
        jx = []
        wt = []
        for (i, j), (sl, u, v, f) in c.loc.items():
            if (i, j) not in h.loc:
                continue
            a = jamp(c.s, t, i, j)
            if a == 0:
                continue
            r, x, y, g = h.loc[i, j]
            k = np.arange(sl.start, sl.stop)
            l = np.arange(r.start, r.stop)
            if len(k) > len(l):
                k = k[f]
            elif len(l) > len(k):
                l = l[g]
            assert len(k) == len(l)
            ix.extend(k)
            jx.extend(l)
            wt.extend([a] * len(l))
        if wt:
            out[h] = (np.array(ix), np.array(jx), np.array(wt)[:, None])
    return out


def spin(c, h, X, back=False):
    i, j, a = links(c)[h]
    n = h.n
    if back:
        i, j, n = j, i, c.n
    z = np.zeros((n, X.x.shape[1]))
    z[j] = a * X.x[i]
    return Col(z, (np.max(np.abs(a)) + 0.000001) * X.e + 3e-16 * norm(z[j]))


def cas(c):
    v = np.empty((c.n, 1))
    for (i, j), (sl, *_) in c.loc.items():
        v[sl] = (i * (i + 1) + j * (j + 1)) / 2 - c.s * (c.s + 1) / 4 - 6
    return v


def insert(c, X, TX, fine):
    # Arbitrary input columns, not assumed to be exact eigenvectors.
    A = lambda c, x: act(c, x, fine)
    k = float(K)
    Y = {}
    Z = {}
    TZ = {}
    TY = {}
    for h in links(c):
        Y[h] = spin(c, h, X)
        TY[h] = A(h, Y[h])
        Z[h] = spin(c, h, TX) - TY[h]
        TZ[h] = A(h, Z[h])
    D = sum(spin(c, h, z, True) for h, z in Z.items())
    H = sum(spin(c, h, z, True) for h, z in TZ.items()) - A(c, D)
    w = -D.ip(H)
    C = cas(c)
    v = Col(C * X.x, max(abs(C[:, 0])) * X.e + 1.2e-16 * norm(C * X.x)).ip(H)
    for h in Y:
        for u in links(h):
            a = spin(h, u, TY[h]) - A(u, spin(h, u, Y[h]))
            v = v + a.ip(a)
            r = spin(h, u, TZ[h]) - A(u, spin(h, u, Z[h]))
            for l in Y:
                if u in links(l):
                    b = cross(c.s, h.s, l.s, u.s)
                    w = w - spin(l, u, Z[l]).ip(r).scale(b, 2e-16)
    Q = A(c, TX)
    B = H + Q.scale(k, 1e-15)
    V = v + X.ip(H).scale(2 * k, 2e-15) + TX.ip(TX).scale(k * k, 2e-14)
    W = w.scale(2) + TX.ip(H).scale(4 * k, 4e-15) + TX.ip(Q).scale(2 * k * k, 4e-14)
    return B, V, W


def angular_check(top):
    # Signed squares avoid all roundoff in the magnetic identities.
    def sq(x):
        return x * abs(x)

    for i in range(top + 1):
        for j in range(top + 1):
            if tri(i, j, 2):
                a, d = form(i, j)
                b, e = form(j, i)
                for m in range(5):
                    for c in range(2 * j + 1):
                        k = i + c - j + m - 2
                        if not 0 <= k <= 2 * i:
                            assert not a[m, c]
                            continue
                        x = sq(a[m, c] * comb(2 * j, c)) * (2 * j + 1) * e
                        y = sq(b[4 - m, k] * comb(2 * i, k)) * (2 * i + 1) * d
                        assert x == (-1) ** (i + j + m) * y
            # Unnormalized highest weight, then ordinary lowering.
            A = {}
            for s in range(abs(i - j), i + j + 1):
                raw = {q: comb(i + j - s, j + q) for q in range(-j, i - s + 1)}
                for m in range(s, -s - 1, -1):
                    a = (
                        hs(i, j, s)
                        * math.factorial(2 * s)
                        * math.factorial(s - m)
                        / math.factorial(s + m)
                    )
                    A[s, m] = raw, a
                    raw = {
                        q: (i + q + m) * raw.get(q, 0) - (j - q + 1) * raw.get(q - 1, 0)
                        for q in range(-j, j + 1)
                        if abs(q + m - 1) <= i
                    }
                assert not any(raw.values())
            assert len(A) == (2 * i + 1) * (2 * j + 1)
            for (s, m), (v, a) in A.items():

                def inner(y):
                    return sum(
                        F(x * y.get(q, 0), comb(2 * i, i + q + m) * comb(2 * j, j + q))
                        for q, x in v.items()
                    )

                for t in range(abs(i - j), i + j + 1):
                    if s == t and s:
                        coef = sq(F(i * (i + 1) - j * (j + 1), 2 * s * (s + 1)))
                    elif abs(s - t) == 1:
                        r = max(s, t)
                        coef = -F(
                            ((i + j + 1) ** 2 - r * r) * (r * r - (i - j) ** 2),
                            4 * r * r * (4 * r * r - 1),
                        )
                    else:
                        coef = 0
                    if (t, m) in A:
                        y, b = A[t, m]
                        assert inner(y) == (a if s == t else 0)
                        z = {q: (m + 2 * q) * y.get(q, 0) for q in v}
                        assert sq(inner(z) / 2) == a * b * coef * z2(s, t, m)
                    if (t, m - 1) in A:
                        y, b = A[t, m - 1]
                        z = {
                            q: (i - m - q + 1) * y.get(q, 0) + (j + q + 1) * y.get(q + 1, 0) for q in v
                        }
                        assert sq(inner(z) / 2) == a * b * coef * p2(s, t, m - 1)
                    if abs(s - t) <= 1 and s + t:
                        assert 2 * factor(s, t) == 2 * abs(z2(s, t, m)) + abs(p2(s, t, m - 1)) + abs(
                            p2(t, s, m)
                        )
    log("Magnetic coefficients verified up to virtual spin", top)


def solve(c, X, v, B, n, allX):
    # Proposals for the off-diagonal resolvent quadratic forms.
    Y = X.T @ B
    L = v[None, :] - v[:, None]
    np.fill_diagonal(L, 1.0)
    R = Y / L
    np.fill_diagonal(R, 0.0)
    Z = X @ R
    b = B - X @ Y
    if allX is not None:
        w, U = allX
        if len(w):
            Z += U @ ((U.T @ b) / (v[None, :] - w[:, None]))
        return Z
    # Project the other measured vectors out of the iteration.
    d = b.copy()
    a = dot(b, b)
    tol = np.minimum(1e-5, 1e-22 / (abs(v) ** (n - 4) + 1e-30))
    for _ in range(128):
        i = np.flatnonzero(a > tol)
        if not len(i):
            break
        u = d[:, i]
        p = np.sign(v[i])
        y = (v[i] * u - c.mat(u) + X @ (v[:, None] * (X.T @ u))) * p
        z = a[i] / dot(u, y)
        Z[:, i] += u * (p * z)
        h = b[:, i] - y * z
        b[:, i] = h
        a0 = dot(h, h)
        d[:, i] = h + u * (a0 / a[i])
        a[i] = a0
    return Z


def block(c, v, X, q, n, allX=None):
    # The separation and inverse here are confined to ONE reduced block.
    # Neither a gap between magnetic copies nor a physical gap is needed.
    # The only high precision needed is on modes whose powers still matter.
    cut = np.count_nonzero(abs(v) ** (n - 4) > 1e-5)
    inds = [slice(0, cut), slice(cut, len(v))]

    def join(L):
        return Col(np.concatenate([a.x for a in L], axis=-1), np.concatenate([a.e for a in L]))

    work = []
    for i in inds:
        if not len(v[i]):
            continue
        x = Col(X[:, i])
        y = act(c, x, i.start == 0)
        u = y - x.scale(v[i])
        r = u.n + u.e
        B, V, W = insert(c, x, y, i.start == 0)
        work.append((r, B, V, W))
    res = np.concatenate([a[0] for a in work])
    B, V, W = [join([a[j] for a in work]) for j in (1, 2, 3)]
    x = Col(X)
    U = x.ip(x)
    assert np.max(abs(U.x - 1) + U.e) < 1e-6
    err = res * 1.00001
    a = abs(v[:, None] - v[None, :])
    np.fill_diagonal(a, 5.0)
    gap = np.minimum(abs(v) - q, np.min(a, axis=1)) - 2 * max(err) - 1e-13
    assert max(err) < 1e-8 and min(gap) > 1e-7 and max(err / gap) < 1e-4
    assert max(abs(v) + err) < 1.005 and min(abs(v)) > q
    # Eigenspace orientation chosen to make the inner product positive.
    dx = 1.02 * err / gap + abs(U.x - 1) + U.e + 1e-16
    Z = solve(c, X, v, B.x, n, allX)
    z = Col(Z)
    tz = join([act(c, Col(Z[:, i]), i.start == 0) for i in inds if len(v[i])])
    az = z.scale(v) - tz
    b = x.ip(B)
    response = z.ip(B).scale(2) - z.ip(az)
    f = abs(b.x) + b.e + 19 * dx
    orth = x.ip(z)
    off = abs(orth.x) + orth.e + dx * z.n
    # (I-P) b x - (lambda-T) z, with P the exact rank-one projector
    rhs = B - az - x.scale(b.x)
    dr = rhs.n + rhs.e + 9 * dx + err * z.n + (b.e + 19 * dx) + abs(b.x) * dx
    dc = response.e + 18 * z.n * dx + err * z.n**2 + 2 * f * off + dr**2 / gap
    return (
        (v, err),
        (b.x, b.e + 19 * dx),
        (V.x, V.e + 163 * dx),
        (W.x, W.e + 325 * dx),
        (response.x, dc),
    )


# Outward rounding for the scalar moments. All interval endpoints are
# Python integers in units 2^-112, including the energy shifts.
M = 1 << 112


class I:
    def __init__(self, l, r=None):
        self.l = int(l)
        self.r = int(l if r is None else r)
        assert self.l <= self.r

    @staticmethod
    def point(a):
        x = M * F(a)
        return I(x // 1, -((-x) // 1))

    @staticmethod
    def ball(a, b):
        y = F(float(a))
        d = F(float(b)) * F(1001, 1000) + F(1, 10**75)
        return I(((y - d) * M) // 1, -((-(y + d) * M) // 1))

    def __add__(self, b):
        if type(b) == int:
            b = I(b * M)
        return I(self.l + b.l, self.r + b.r)

    __radd__ = __add__

    def __mul__(self, b):
        if type(b) == int:
            b = I(b * M)
        z = (self.l * b.l, self.l * b.r, self.r * b.l, self.r * b.r)
        return I(min(z) // M, -((-max(z)) // M))

    __rmul__ = __mul__

    def __pow__(self, n):
        if n == 0:
            return I(M)
        if n == 1:
            return self
        z = self ** (n // 2)
        u = z * z
        return u * self if n % 2 else u

    def __repr__(self):
        return f"{(self.l + self.r) / (2 * M):.11g}+-{(self.r - self.l) / (2 * M):.3g}"


def measure(t, ns, q, p, verbose=False, limit=False):
    assert 0 <= p < q < 0.99 and all(n >= 6 and n % 2 == 0 for n in ns)
    heads = 0
    start = time.perf_counter()
    records = []
    count0 = count1 = 0
    largest = 0
    for s in range(2 * max(t.d) + 1):
        for e in (1, -1):
            c = t.get(s, e)
            if not c.n:
                continue
            d = 2 * s + 1
            count0 += d * c.n
            if max(c.D) <= q:
                v = np.empty(0)
                X = None
                m = 0
                allX = None
            elif not p:
                L, Y = np.linalg.eigh(c.panel(np.arange(c.n)))
                a = np.argsort(-abs(L))
                k = np.count_nonzero(abs(L) > q)
                v = L[a[:k]]
                X = np.ascontiguousarray(Y[:, a[:k]])
                allX = L[a[k:]], Y[:, a[k:]]
                m = count(c, X, v, q, p)
            else:
                v, X, m = find(c, q, p)
                allX = None
            largest = max(largest, m)
            count1 += d * len(v)
            data = []
            if len(v):
                parts = block(c, v, X, q, min(ns), allX)
                for i in range(len(v)):
                    data.append([I.ball(a[i], b[i]) for a, b in parts])
                if limit:
                    for v0, b0, *_ in data:
                        if max(abs(v0.l), abs(v0.r)) * 100 >= 99 * M:
                            assert 10000 * v0.l > 9999 * M and 10**10 * b0.r < -M and d == 1
                            log("Dominant mode: lambda > 9999/10000, f < -1/10^10")
                            heads += 1
                if verbose:
                    log(
                        s,
                        e,
                        "d,m,k",
                        c.n,
                        m,
                        len(v),
                        "first",
                        data[0],
                        "time",
                        round(time.perf_counter() - start, 2),
                    )
            r = min(c.n - len(v), 2 * int(np.count_nonzero(c.D > p)))
            records.append((d, c.n - len(v), r, data))
    D = sum(n * (2 * i + 1) for i, n in t.d.items())
    assert count0 == D * D and (not limit or heads == 1)
    if limit:
        # A direct finite check of the variational numerator. After division
        # by the positive head power, the remainder costs less than 1e-13.
        assert D == 1357 and F(q) < F(99, 100)
        assert 9 * (D**2 - 1) * 10**13 * 9900**4734 < 9999**4734
        log("N 4736: Y/(N*lambda^(N-2)) < -1/10^10 + 1/10^13 < 0")
    log("D, dimension, represented, maximum panel height", D, count0, count1, largest)
    result = {}
    Q = I.point(q)
    P = I.point(p)
    for n in ns:
        a = Q ** (n - 4)
        b = P ** (n - 4)
        z = y = u = I(0)
        for d, k, r, data in records:
            # Discarded trace power (degree n-4), and mixed resolvent terms
            m = r * a.r + (k - r) * b.r
            h = I(-m, m)
            z += d * h * Q * Q
            y += d * n * 9 * h
            u += d * n * 81 * n * h
            for val, f, V, W, C in data:
                scale = d * (val ** (n - 4))
                x2 = val * val
                z += scale * x2 * x2
                y += scale * n * x2 * f
                u += scale * n * (x2 * V + val * (W + 2 * C) + (n - 3) * f * f)
                dist = min(abs(val.l), abs(val.r)) - Q.r
                assert dist > 0
                mixed = 1 + (2 * 81 * d * n * a.r * Q.r) // dist
                u += I(-mixed, mixed)
        assert z.l > 0
        result[n] = (z, y, u)
        if verbose:
            q0 = (z.l + z.r) / 2 / M
            avg = (y.l + y.r) / 2 / M / q0
            print(n, z, y, u, "mean", avg, "var", (u.r + u.l) / 2 / M / q0 - avg**2, flush=True)
    log("Elapsed", round(time.perf_counter() - start, 3))
    return result


def heat():
    """Six-site and two-boundary heat traces at beta = 23/4, K = 4.76124."""
    from functools import cache
    from math import isqrt, comb
    from fractions import Fraction as F
    from itertools import product
    import numpy as np

    if not __debug__:
        raise RuntimeError("verification requires assertions")
    B, W, S = 2**39, 2**80, 2**110
    K = F(476124, 100000)
    beta = F(23, 4)

    def weight(e, up):
        # W times an outward bound on exp(-beta*e).
        x = -beta * e
        if x < -64:
            return int(up)
        assert x < 64
        t = 1 + (-x if up else x) / 2**45
        if up:
            z = -((-W * t.denominator) // t.numerator)
            for _ in range(45):
                z = -((-z * z) // W)
        else:
            z = (W * t.numerator) // t.denominator
            for _ in range(45):
                z = z * z // W
        return z

    def trace(A, shift, up, pair=False):
        # Integer matrix A/B. Use only exact integer products after the proposal.
        n = len(A)
        assert 1 <= n <= 1024 and A.dtype == np.int64 and np.array_equal(A, A.T)
        assert np.max(np.abs(A)) <= 128 * B and np.max(np.abs(A).sum(1)) <= 256 * B
        if pair:
            k = n // 2
            e, V = np.linalg.eigh((A[:k, :k] + 1j * A[k:, :k]) / B)
            V = np.vstack((V.real, V.imag))
        else:
            e, V = np.linalg.eigh(A / B)

        def split(a, m):
            assert np.max(np.abs(a)) <= m * B
            h = np.rint(a / 2**21)
            l = a - h * 2**21
            assert np.max(np.abs(l)) <= 2**20
            return h, l

        h, r = split(A.astype(float), 128)
        d, g = split(np.rint(e * B), 128)
        U, L = split(np.rint(V * B), 2)
        G = np.hstack((U, np.vstack((-U[k:], U[:k])))) if pair else U
        assert np.max(np.abs(U.T @ G - 2**36 * np.eye(len(e), n))) < 2**23
        R = h @ U - U * d
        assert np.max(np.abs(R)) < 2**29
        R = R * 2**21 + (h @ L - L * d) + (r @ U - U * g)
        assert np.max(np.abs(R)) < 2**29
        R = R * 2**21 + (r @ L - L * g)
        assert np.max(np.abs(R)) < 2**46
        off = shift + (1 - 2 * int(up)) * F(1, 2**21)
        return sum(weight(F(int(a), B) + off, up) for a in d * 2**21 + g)

    def rt(p, q=1):
        return isqrt(p * S * S // q)

    @cache
    def phase(i):
        pi = 314159265358979323846 * S // 10**20
        a = 2 * pi * (i % 180) // 180
        t = S
        x = y = 0
        for j in range(54):
            if j % 2:
                y += t
            else:
                x += t
            t = (-1 if j % 2 else 1) * t * a // ((j + 1) * S)
        return x, y

    # The real pair v, i*v needs just one residual.
    words = [[] for _ in range(13)]
    pos = {}
    for u in product(range(5), repeat=6):
        m = sum(u) - 12
        if m < 0 or u in pos:
            continue
        v = u
        l = 0
        while v not in pos:
            pos[v] = (u, l)
            l += 1
            v = v[-1:] + v[:-1]
        assert v == u and 6 % l == 0
        words[m].append((u, l))

    @cache
    def hop(p, q, i):
        return tuple((-v * rt(p, q) * B + S * S // 2) // (S * S) for v in phase(i))

    A6 = 0
    for h, w in [(0, 1), (6, 12), (10, 20), (12, 12), (15, 15)]:
        dim = 0
        for m, orbit in enumerate(words):
            for k in range(4 if not m or not h else 6):
                take = {u: l for u, l in orbit if l * k % 6 == 0}
                n = len(take)
                if not n:
                    continue
                idx = {u: i for i, u in enumerate(take)}
                X = np.zeros((n, n), np.int64)
                Y = np.zeros_like(X)
                for i, u in enumerate(take):
                    for a in range(6):
                        X[i, i] += (u[a] - 2) * (u[a - 1] - 2) * B
                        for s in (-1, 1):
                            b = (a + s) % 6
                            p, q = u[a], u[b]
                            if p == 4 or q == 0:
                                continue
                            z = list(u)
                            z[a] += 1
                            z[b] -= 1
                            v, l = pos[tuple(z)]
                            if v not in take:
                                continue
                            x, y = hop(
                                (4 - p) * (p + 1) * q * (5 - q) * take[u],
                                4 * take[v],
                                s * h + 30 * k * l,
                            )
                            X[i, idx[v]] += x
                            Y[i, idx[v]] += y
                X = np.tril(X) + np.tril(X, -1).T
                Y = np.tril(Y, -1) - np.tril(Y, -1).T
                H = np.block([[X, -Y], [Y, X]])
                mult = (1 + (m > 0)) * (1 + int((not m or not h) and k in (1, 2)))
                dim += n * mult
                A6 += w * mult * trace(H, 6 * K, True, True)
        assert dim == 5**6
    assert A6 * 100 < 187 * 60 * W

    # Auxiliary scalar and vector reduced matrices, one entry per allowed pair i<=j.
    spins = [0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 4]
    Q = {}
    C = {}
    q = iter(
        [
            -1864026,
            -465952,
            18971837,
            -17065534,
            -1009742,
            -3001740,
            5646099,
            3053137,
            22048054,
            -6972126,
            675175,
            535940,
            21908918,
            -1299972,
            26718799,
            15193253,
            -507106,
            42701692,
            38191498,
        ]
    )
    c = iter(
        [
            -5710372,
            -11921022,
            -4157742,
            -785631,
            768245,
            -5715287,
            13231493,
            -3738175,
            -862479,
            3678205,
            -2166317,
            408138,
            6834761,
            -273776,
            2758600,
            599724,
            -4654448,
            2181599,
            -368508,
            -2464855,
            -1456846,
            7031559,
            715187,
            1932397,
            -2526634,
            770983,
            8758190,
            -169795,
            246270,
            -1281982,
            6234698,
            1934558,
            1461448,
            4700222,
            -851408,
            -1744441,
            5690159,
            -389923,
            3912231,
        ]
    )
    for a, i in enumerate(spins):
        for b, j in enumerate(spins):
            if b < a:
                continue
            if i == j:
                Q[a, b] = Q[b, a] = next(q) * S // 10**7
            if abs(i - j) <= 1 <= i + j:
                C[a, b] = C[b, a] = next(c) * S // 10**7
    assert next(q, None) == next(c, None) == None

    def mul(*args):
        x = S
        for v in args:
            x = x * v // S
        return x

    @cache
    def cg(i, j, J, M):
        # |J,M> at left magnetic m, right M-m, normalized by a common positive factor.
        u = i + j - J
        d = {2 * i - b: (-1) ** b * comb(u, b) for b in range(u + 1)}
        for t in range(J, M, -1):
            a = {}
            for r, w in d.items():
                l = i + j + t - r
                if r:
                    a[r - 1] = a.get(r - 1, 0) + w * r
                if l:
                    a[r] = a.get(r, 0) + w * l
            d = a
        z = {r: F(w * w, comb(2 * i, r) * comb(2 * j, M + i + j - r)) for r, w in d.items()}
        v = sum(z.values())
        return {r - i: (-1 if d[r] < 0 else 1) * isqrt(int(x * S * S / v)) for r, x in z.items()}

    def Z(i, k, m):
        if abs(m) > min(i, k):
            return 0
        return m * S if i == k else rt(max(i, k) ** 2 - m * m)

    def P(i, k, m):
        if abs(m) > k or abs(m + 1) > i:
            return 0
        return mul(rt((k - m) * (k + m + 1)), Z(i, k, m + 1)) - mul(
            rt((i - m) * (i + m + 1)), Z(i, k, m)
        )

    @cache
    def dot(i, j, k, l, J):
        a = cg(i, j, J, J)
        t = 0
        for m, w in cg(k, l, J, J).items():
            n = J - m
            t += 2 * mul(w, a.get(m, 0), Z(i, k, m), Z(j, l, n))
            t += mul(w, a.get(m + 1, 0), P(i, k, m), P(l, j, n - 1))
            t += mul(w, a.get(m - 1, 0), P(k, i, m - 1), P(j, l, n))
        return t // 2

    @cache
    def end(i, j, k):
        if not abs(j - k) <= 1 <= j + k:
            return 0
        m = j if j == k else 0
        a = cg(i, 2, k, m)
        return sum(mul(w, a.get(r, 0)) * (m - r) for r, w in cg(i, 2, j, m).items()) // (
            Z(j, k, m) // S
        )

    def side(grow):
        labels = [
            (j, a) for a, i in enumerate(spins) for j in (range(abs(i - 2), i + 3) if grow else [i])
        ]
        ham = {}
        vec = {}
        for j, a in labels:
            h = []
            v = []
            for k, b in labels:
                if j == k:
                    u = Q.get((a, b), 0)
                    if grow and (a, b) in C:
                        u += mul(C[a, b], dot(spins[a], 2, spins[b], 2, j))
                    if u:
                        h.append(((k, b), u))
                t = (end(spins[a], j, k) if a == b else 0) if grow else C.get((a, b), 0)
                if t:
                    v.append(((k, b), t))
            ham[j, a] = h
            vec[j, a] = v
        return labels, ham, vec

    def moment(r):
        A, ha, va = side(r == 2)
        Bside, hb, vb = side(r > 0)
        total = dim = 0
        for J in range(13):
            for p in (1, -1) if r != 1 else (0,):
                idx = {}
                base = []
                for a in A:
                    for b in Bside:
                        if not abs(a[0] - b[0]) <= J <= a[0] + b[0]:
                            continue
                        z = p * (-1) ** (a[0] + b[0] - J)
                        if p and (a > b or (a == b and z < 0)):
                            continue
                        d = 2 if p and a != b else 1
                        idx[a, b] = len(base), 1, d
                        if d == 2:
                            idx[b, a] = len(base), z, d
                        base.append((a, b, d))
                n = len(base)
                if not n:
                    continue
                H = np.zeros((n, n), np.int64)
                for row, (a, b, d) in enumerate(base):
                    sums = {}

                    def add(x, y, v):
                        if (x, y) in idx:
                            col, s, l = idx[x, y]
                            if col <= row:
                                sums[col] = sums.get(col, 0) + s * mul(v, rt(d, l))

                    for x, u in ha[a]:
                        add(x, b, u)
                    for y, v in hb[b]:
                        add(a, y, v)
                    for x, u in va[a]:
                        for y, v in vb[b]:
                            if (x, y) in idx:
                                add(x, y, mul(u, v, dot(a[0], b[0], x[0], y[0], J)))
                    for col, w in sums.items():
                        H[row, col] = H[col, row] = (w * B + S // 2) // S
                total += (2 * J + 1) * trace(H, 3 + (1 + r) * K, r != 1)
                dim += n * (2 * J + 1)
        assert dim == 49**2 * 5**r
        return total

    m0, m1, m2 = map(moment, range(3))
    y, H = F(94, 100), F(1029, 1000)
    defect = F(m2 - (H + y) * m1 + H * y * m0, W)
    assert defect < -F(1, 100000)
    log("A6 upper in millionths", -((-A6 * 10**6) // (60 * W)),
        "auxiliary negative margin in millionths", (-defect * 10**6) // 1)
    assert H**6 + F(939, 1000) ** 6 > F(187, 100)
    return H, F(939, 1000)


from fractions import Fraction as Q
from math import isqrt


# Bounds on positive powers. Unit = 2^-104, exponent mesh = 2^-52.
def rp(x, j, up=True):
    assert x > 0 and j >= 0
    M = 1 << 104
    d = 1 if up else -1
    e = d if x >= 1 else -d
    a = -d * ((-d * M * x) // 1)
    b = -e * ((-e * (1 << 52) * j) // 1)
    y = M
    for k in range(52, -1, -1):
        while b >= 1 << k:
            y = -d * ((-d * y * a) // M)
            b -= 1 << k
        a = isqrt(a * M) + up
    return Q(y, M)


def eu(x):
    # exp(x) <= (1-x/2^64)^(-2^64).
    M = 1 << 128
    assert abs(x) < 1 << 64
    y = -((-M) // (1 - Q(x, 1 << 64)))
    for _ in range(64):
        y = -((-y * y) // M)
    return Q(y, M)


def purity(p, j, h=None, r=None):
    assert 0 < p <= 1 and 1 <= j <= 2
    if h is None:
        assert p > Q(1, 4)
        u = (1 - p) / (p + rp((4 * p - 1) / 3, Q(1, 2), False))
        h = u / 3
    else:
        u = (h - 2 * p + rp(h * h + 4 * p * (1 - h), Q(1, 2))) / (2 * p)
    assert 0 < h <= 1 and u >= 0 and p * (1 + u) ** 2 >= 1 + u * h
    f = 1 + u * rp(h, 2 * j - 1, False)
    g = rp((1 + u * h) / r, j) if r is not None else (1 + u * rp(h, j - 1)) ** 2
    return Q((f * (1 << 64)) // g, 1 << 64)


def tail(n):
    # Requires a_n<=1/(15n), v<=5000 by time 5.07n, a_(16n)>=0.
    assert n == 296
    A, v, first = Q(1, 15), 5000, Q(507, 100)
    for d, t, b, m in [(945, 507, 54, 15), (1150, 350, 43, 15), (1280, 266, 35, 13), (0, 219, 31, 12)]:
        d, t, b = Q(d, 10000) or 2 * A, Q(t, 100), Q(b, 10)
        assert first <= t <= b and 0 < d <= 2 * A
        V = eu(t) * (eu(t * d) * (1 + v * eu(-2 * t)) ** 2 - 1)
        p = 1 / (1 + V * eu(-b)) ** 2
        s = 1 / (eu(2 * b * d) * (1 + v * eu(-4 * b)) ** 2)
        w = 2 * ((m * n + 10) // 20)
        j, z = Q(w, n), b * n / w
        assert n < w <= 2 * n and w % 2 == 0
        p, s = purity(s, j, r=p), purity(s, j)
        for i in range(501):
            assert z >= 1 and z * w <= 120000
            if min(p, s) * 363 >= 301:
                break
            W = 2 * ((31 * w + 30) // 60)
            assert w < W <= 2 * w and W % 2 == 0
            j = Q(W, w)
            x = purity(s, j, r=p)
            y = purity(p, j, eu(-z), s)
            p, s = purity(x, j, eu(-z / j)), purity(y, j)
            w = W
        else:
            raise ArithmeticError("tail did not close")
        log("Branch: starting width, joint steps, terminal width, terminal time", n, i, w, z * w)
        n, A, v, first = 2 * n, 4 * A - 2 * d, -((-V) // 1), t / 2
    assert A == 0 and n == 4736
    # P(1/10), the inverse estimate for one crossing, and e < 3.
    assert (1 + Q(1, 300)) / (1 + Q(1, 10))**2 == Q(301, 363)
    lmin = Q(10, 11)**4
    assert (4 * lmin - 1) / 3 > (Q(4, 3) - lmin)**2
    assert (Q(11, 10)**4 - 1) * 10 < 6
    return Q(1, 120000)


PACK = {
    111: (
        [3, 7, 6, 4, 2, 1],
        b"c-rGwdih@50g0alZ*{cl+Fn^nM+ByC_`_dZX}MkbhV!4}UWJUE8FwuhEoEC5c5UXiWB>kddek#nrRVA8M<kex7wCT3qIFr<Iy5mq"
        b"S=@-3gK?75E`d4ouCLe?a!cmr>$a+}S;s#GF5VaN`6OGtv%dJpc@Fzm9kcjzW8&w1d&R@&2<Vq9vRD>!2@B2se|s1Eu`?4M?tbff"
        b"X`@9{Ww5}{D@{4|-KwR2s>iQvu~a<%;{TD(Y~9t1J{~<9TK{XiZ|QYgp6C+0xQhX%EQ<x=H!Ce!DZ3@SJlW{U8J&62sVs-L=HGh}"
        b"zU;b<g<V%yG?P>6?UzYUKg>QMC1Lx0iDG{k_p}Ae^~JYveawuPoh9iJvE*jq^7{f#VK$fA=l{^;7Wo#~QJj+*aOzFllNC{Hg1<7#"
        b"zCB&Wb<B6d_qj*1;%@%xT9V_s>xW{=>eH$19V)j<WZi<UOS2YQ&hP8EX=dlZZS=a#`PY8m4Lh4<&R%m|=DFEj>d6Z^^`I@>I{rcI"
        b"Chsj3Os7AwoYW9H_nv%H#+wzEznK#kRPeB}GBPnTGO;o+FoGD23=*u&3=B++T&xT%jEp=?EQ~-I1|VQ$VqoH9XJuew=3(SyVqjol"
        b"W@2P!U}9wfN;5GrGXoVdgV|ukKw$<BMrKB4AeRFu%FF;%05l&YDa-=2f{BHbi3zBV5iG{Uz{||U#L37CGJ}Z~WG6@*XeSF3$WRbw"
        b"VB}{88pFg0WOFdG0Odd?f{kZkWB~xWNW<m",
    ),
    280: (
        [7, 16, 17, 12, 5, 1],
        b"c-nPT2|Scr8-JI1XGhtWh#4`+u92dPFkw)Zv1F8eExWo=Nw%~MSt3M2Wvf(DLMc+Y3SCi&8>(9&X+f!PHqpJ`edqjU&OGNi=lL(s"
        b"d095GnYM&|Yt%Z*+;w-K`jD`Hq|5Ca0sq&vy!TaS4!C)pHm~f}KC<s~v68}e_1?zd_R~r|PgX|Mujz=;e1q}PAU`*0-|Jj$|3_nT"
        b"^V5dX>HJC2c1mlqUw@^abnnCU3?*aylJaL6%uZx9p=Q^pnNVcJ^64Gn=lcM<=Y1S?b-9Re$v1n0+7bB36-UM9ZvyG2z70jgKXCqv"
        b"g$j*nOXeg<Z)W#(wishB>POgx&v?K1^Zm?>wXvrewkB}@=$)P8`KMkBo*PWjl6d*2lT~GAPO6*bt3>U%kRVT%vdd+%@DHF<C}c{*"
        b"TU_KXVu66w^Fw|`t<CTAn_6wU3g;{|UrqWa`YgR>G3-C5YTO?_<$EDcscw7o+bb>V@`;Tn`|)K#R%4Qn$D%gvO3WJBRy3h&H#@BH"
        b"xSC}=5qw03F*%a-CayWT*;=dRSkn=KKKTB$ip}R?;Kh#BOFO@=+FDum<4LMaF{;!oVanq>MFuw;qOIKX`Q3+rFOp(<XY*)2N3X@V"
        b"$y!7`p9F$BPZ*7(>EU`~pD;C3Kh!)kb{zIm)Jl8np4_D$z2*D$PJ3+Suvx$m+M%NAban5U{STIT9dJLXpWJ?}!_O)f=UqDbtn|X2"
        b"^61yTo)wmLwv6vv$B$3d6-pY=haO$No3(x$J^bA7M{5{T{xdgKEz_=cubNz1Cx0|a$CjyYL&?4AGjU@Xqior^=hO1{W`&KvUoXDB"
        b"8#?qs2%mJ@a`Ubd&k@I1T%cTIf?0uJUUGqvpxuDKOXqo%N=k+H+&25N<Bg>UZa9fH<wjTaIqMWFZ@Hk+y7yrBEyoM;*Rvnbv{a{b"
        b"`%*pz`>Na24+%}ILni`rp?F68WckiI^P=4!@+y18v;KmgN}nvaa>vN0OW#Xs@;dD*atQrqN^jccOX8*6kn*A9K<=&Szmvk63QP0U"
        b"dgwY`icX$X+b`WL>SehoOh(0y0n377R=|}Z-@<XH8=CK}ySGR5N%wyDdA;S8<6v^pdJ^fz-?0--Wh+Ij^|BHf=fSG4)E{?z4}Fjv"
        b"ksP%(^%$ynpcj-|b}+iGOomyQ|J818ExpaT*xW<T_KWJ=dj?CO*^P>k48CF_JvDnVj9~Wa_wR~w=>q^$CFpI=`C5x>t(B4y_3`;("
        b"7ccc4bC9tZSZOupvj!9l@j6?vG~T6gbfrSAN#0#qjWY`L`T&b>bm6(K!(n#E8xE(OYw2zk`Br_vGyG-LqdFJEH&}1x0cO3GX_~D~"
        b"nq6+cOhvFxkz2{tL4}GA8~-eUA>53m!h_}w39){1Vxi7!+%NCy7Vdk#qWmb@q+Jy$kzK8tl6hwJB?5{8K_lrb+q=f+u$jVySY|Wv"
        b"&Oy2Ko8D^KtaojJRA1U3CE~x4zFLy3J%rNR5tB$qM(Ctcux5zLlLuK=aM7*N<lKPG`Qz;+W6PITH*fj4-QfB8eyI51iKib;&2cN2"
        b"i-LQ<#cUe9<LVus>=~Gt9l2IV*ZpyHlAV+jCA+Vd*}&?*8ZR1h+pE)kGgY(d{A^89lxBy3Tj0(7G4iLcnSzL2e?ecNm-Iw-YDiqi"
        b"e(L421lG7WL#)kZX8Lf~Y5Y5-QSq>6Lv`DGP7h?_MH@F;7Ojpe8uA8HnylXrV%6pHqa3Xwk4}`c0tbW~F`be0{(}}THR`uDC*)aN"
        b"F*&u-D|3~k-QU)fe*BYD#4WfM4~?f(=UKnPQi-bYFL@3Dq5f|t8#b8z7I~oj)`uJMJ*rBdpGs(cGKM#9dra+(`O_=Z=^px0v;aCo"
        b"=Dv#QiBe(_D;id7B@U@uox6(ff|Et?$$MgN^~jJN*3HUE1*KZZ9+aQiNyY7PdNoIgF<@D!uG9+A?UK${Ug1wOy(ZQSnVCWeO?3Lu"
        b"Tat!RX{l2d&PeRN1X{DTGT0o~iBQ$91$#X?8)T%UCm-=daZ}}V6DaU9XAkWYVgGX6y1wl>z;{#G+Qau8y$P-)T_a+;+>*-#X>GG5"
        b"VOyMB+D|-SX<ek-Y3;9<-`wz0^kZ%k?e50Gl<U3~NOVz^+A-I>oKS`PIvG!uMYfJ@xgQa?(&1sw=djJ%N#+q*6+6kFUu&T)uZncg"
        b"b%UkpK`2<lA01D9dMQ~*A)({AhpRPE8lyt9J~U-6fl`h!C>A4TK1;t8y<xN^Lb>eIyZ$pO(pvgAC{EEYPTNy%85_D)iF}Z?4};>g"
        b"-FqE@<eIclgD4#nTf-GKPKG<iru#A_edlx}1EW)g@#N$E&DA6N`2ri=M0|Ben3{Ovx|~q&M4eFa%B*ZP5w)8;B0b7`58TnNkGn0b"
        b"(?(_n--OI}5Ij$P5=hn8IALHWs2FeSM<5MnN-bX%;h3d{-6RroHD&+a(6Ae6jtI6<Tw1zTQ8pfh#FCJ(wGOsxkBM%4NN#2-y{tm("
        b"_T;?S8Ezk-<*ea%04Y~4V)c^kQ9<!-N2K)~e237|1}T=ZYU_hzw7ldoyC3@Ix~R?-H@Jx1^gLEcAJNN$mcgM&N_(oeY@E9|CFl$#"
        b"Rt0Ck95R4a8}xQzEk2e$64l7YqU$Xj2fEj1)3bHGANwD|B-|)9^8erfN%T7}7uQY*keZ_yq?8XXvkBkrg-_i3aZ2VW5+|6kzGU@z"
        b"rU@OS8C>bkMuzKxN()|6yuvGwI;9Ec+QiiAh?dVuJs`JVY+-4-C`8}#a#iz&YQ*h9>~^|y*wpv-Bav->fPf5MwYC(aczAgfF*>sI"
        b"#mW2=WHK1Yd@$SFh_^d&*WrE>zRN1$dZE%cue&95q347BAuVQ3etR~^pCrARKvdcsQmux&O_)RbFwf$;_D<{(Icu;kw<XKgMKI98"
        b"FKd}^RQ_b5<i1m)Vm%26Nka-qw2#spA6xYs!ynvim@RusUX&CDXb-DCx1mx|gR;>(Pc1!5sy_PrBUfRq^~-1;R*{lS=@FmZ4pQd>"
        b"opCP8wEHS|y=<whm892Ym4MEK&P-~#BsM};(F6+xKB+Zdqtb1dE!<kIu5!C6-3GsrlpN$8B)Ue<N;3=NX8ziNf)QQS3;Qxk;%|z{"
        b"r!;JH6IIGJD?etAMY~H=h3VbfC}Rq`=`_*`*OE&spjXjrBT`>&Ny6hS+}1g7^`j-)nN!dP<FsoLpx26=ZPo;Jtn~$PyCq^o*L9tg"
        b";%SXPv>AqJ$P-;MBifZ<Yc;UTPy?rIBzp`?Cis?$_BJomuM0kTa=qL)a!*%*G-WVSy&#e)PMt}m$y45vW@Rx0!kUdno?B}|R+vAQ"
        b"@hqGgycldtpTGvwCQww%Q0*E`k5<`&cT*B{oPmqb29X`|>Kz-2(hSo-3v!TB_-|qI*1bW0=v=N`KI>a0@bVtwW=_O5TEVs=LH%Nf"
        b"l6OU@^rDF-!FFgfqsanw#|?Uj{f4}F+&ST^vJ7R_S-2-|#Kc=C=Hr@L>tt7%%_g(ms**Yf{j}O@dmiB8#*T!P2)Z}`58Gt-DBTAo"
        b"j8+?_Y50e<ZIr>eV-!!WcFuStBu{G26wM%yZ^bsK(=r7z-ihhKt|*tYDGAnO0T>H{APj>bz<ofF001x=06A06e*gv$m>q(-Azlsu"
        b"p@I1s_nZ9#{#@ooxGVqph$9F)2lX?b03&E_b%<LP2LcELfxII?HUjWxE&{{Qd?AE~k3Z$(0T-&U&*F?lpn!kOi8vGr;ZOr1US%OX"
        b"3PiDC03eS)0O24mR*)?bF8~X`AP3R>17X;DaO%JiFNlI5PBQltn2!TuOAK(T%*zO((0nAk4~H$pmz*mf$fwVz1oAe*Kk@SixL9?L"
        b"4G;kS!u40$APD}KC!7ToiUWg}i33q6-dPZUK~NCL$A@Ky`2GVp6q>t%ix5P?3!-o-0gJrhKkx!5uB`uV6OL-&B5f8Cgy97u|CfUZ"
        b"ghkkOVGajw#u79PBfJjf8j8X}5VEkDgBWI8&x>Hte1s6cf7w3rdK`l1t%1OQm52GQ!j~3WX#a&QK^Q_q^GO75w{Z_9veBUUHe%U*"
        b"g#0v}9Ygp>V0pKIGlu~TuRC~tqZXV;0q}f5Xb~KE5e^VoxWd4%Hx~G%*%r4B^h+OsJl|j*YcyvSGoQulP6(Li$yE~t{?lb}v4uaY"
        b"E#=VXzetFDzTE8`JK%W{I0MDUgn)~#!aq(Yax~y}DTarYJy7!nd2cOv(Ovrm7>aurc|igv4f*+wLpbQ*{{ftJx{L",
    ),
    500: (
        [13, 30, 29, 20, 10, 2],
        b"c-pOZ1z3}B+y0*Q1{>ReZRF@08{J)#?vxG%q#Hy)IweGq5HV0tK}AFm6fi*q3_!pj6cr5QhnN^2C<?~=f8X!@f6sC3*mlQt-}iZ)"
        b"=Xqbx+<YR}rQIVA?bU6^#>xB?`Nex*M`C-*Eeqxj^^;?y-r}hh+v5F(V#X=#2EqM2Pt`Xzk5cK8ud6=7s}Ne%^_jX4dz4h%>;Lin"
        b"FfaTRmz}tf0AfD~FZR23dCPNC>Ob~!7t5h-b`@K7z3S7{KN;U0V?jRBI8J&(NV%0^eH@#(ed$yYcsgv`DZj7N%9}fPbc$Vgwb$3F"
        b"-5O6-d*{MNWx0oofO=P$W8?PZTSIm$m2PBb(m7kb#k1B;{E`!Yg$NU`f1nZd)dn$nJ1HXp?}yTlkzA+4R1#Q=lFwv}2b)d49yN@k"
        b"l8$y|4l+zWSMwsZUivUbZ}v0_%7;QL?>Jlqw$<JiFh6;2t8s30p-!T8S-NujYguj~s$-nHJ+U9O5MXxYoXDb4LF!%c_nDD)@<xQE"
        b"qD1oi;pe=m%ngQ7PwQh+%rMdqgK=Ao{PL-uodM}D#d_i`0xsmi=CA1XWTRTWExaCWYgux1y^&G#C@c51@$Q#7wKb*J!!ojmvp7l7"
        b"lG0<M@90;}_nI-<m3O2bxuxNjGH!b?tKYD9Sh=$QhUO<3y{ld~4oN}v4%r(;qr(^H;-F~?N1!+M2PZJnj$gd@@z!Fg-;yMEF?D>7"
        b"OGhBk>H#07UFPbwUGO-G=T-EHR#Wf&(+efxxzZL--y_~cFeabeYB`%AD{~1Bsvaw0zIp$-&=5oPhRw4w{l`6lB`i4(5Zw>?6mR=e"
        b"J4sbsf&n~kXKrTfkUw^g{dO<?`rN$jDR)Yatbaac%VN<81{x+U5a!^R*U2yNtcAR#D*w}BX!}m3>;f~;O)(4Z(U6=ZyFELeeAzE="
        b"p`V*sit@FK_tsL_aZE8wf^*vcr48D$y*&9W`%RCOOKne{>;{d_vNdNW-AL}45!pAzHqtt6y;Y&*5$k;kWO2XQV)Kzl^z-Kj-1M?a"
        b"Q_{nxbg91e@VGmEv5#L}Gyz5n>x^Vt;Adp(_l*ehpZ(lS|LPO2lpVaO^-8rtu&|yhqWh%lW69HFb&Qewy{&Qc=-V|H+afSNTV+2q"
        b"+y=3i$kySnC(Mj*zi?Jral?zqwuQRb2FgGuNNXznYEfTJi^S}~Vyr38u+zyDu1%~j0!k(-Qa$fQ2i;5xrj$-u7{A_-e^Er#+(KL~"
        b"!;r7cl;p6#BT>Fa`~-ZV|D*EU^<(z_YUdn0__e2)_jhMmhxQ4&NOdo;IYmH4zLpfmMwuM~`{Aw~skS`Jb^MdulNW}5wgeKKRdDvB"
        b"x)k@8i~Bgz#l>32Z{#mBy&YEUC_B|9s}Lq$OW*m97C0o+k?m#?x?zU^*U1N0HTNGGzI)^|M31^4r}siGirenM9NFfO{qu=kc^Y@L"
        b"LZ83I`gFg&2I0BvcW7X+7d_hO_P%gJ^T?at!tUWR%V0nE_rao{j?K($j1zBaCC%?P;k{Td%~Y|_m}}cIJT6CxwU7<`M0Lom5`I~-"
        b"6jDoK$#uHk5&w+gJ=*E~C7{=@Co3ei>G)7}O^fuv4dy1FX{?k<sr{Aep@*I*xjMF<X9k@O@>%3t2YmZ1_)VJA1p{e2J5QT-W_CMU"
        b"r|<vDa?~PVTZ8y>qzS?OIJyxUcB-98$oc}@vqZv5{E6qM1N`xsqRLYH3%Tm2QK5lDDMovy9I~iwiZ>+9oi86T>AA#|v#Y*0l<59u"
        b"_`|_4kBjJmi`;%Xkzc%Bf=tknQ;VRd%oBtH&d^KGxa4MT#Jt*n&0Z*m=d*aWo9vBErdiE#V{(T|&lDYbF+n&c+A;a*!gHU{+U-)b"
        b"(CB>6tPsAPi9MHhOM7mUnLAn+=V)HLQNTyQkTllKuX}6D1ANk1lO@OViqsLOm&7RBeN|>t4y3ysyx=3*{(BZoz9t4f&(nzeq!X`s"
        b"q4FBp+fr^O<()E1dbAlRsj&6Kg~oj)(A@bYpVPCd$@ej_@^@8^sypgl;^-uNG2D8_d$-Hjyl3=|_5pQ0wsHB^2bG}_X_FiY8^ai1"
        b"b)Al+J$y|M2@?RcE!CON^+kIdzj<)4y?*$_xvY-O%2nfHqm{tUx;uKQTT(vP`6`_=QJ79m&3va%`g&jYg`DAjP2Jgm)B7a5ouKe{"
        b"Zn}GD1wKj=iz7lQb<C}oq3YB|k-<=!UDKD3?=5HDC}q1|7{B+vj3)c(hwH@M0c{vi`mD7}o}gSkds>;hFG;l~GLOWm(<PrW6e4(E"
        b"cixPVXBB&G_OvG5a6@$aw(*$kgtS8)8+SQr(aoj1(pm^<sfiFFPp*IDULEW_nHa!&X~CGS=ltfuRx9G=lVSSrj<yXdm3kpd?<VQo"
        b"b3c4Lw81~nudGLpFX3du$ELHg<pot6TJRq;Gh|9%yw*{29o{vQB&?JArmtS7#0funcv1Vjw$VgxUb^D@$E^LDLam&x4HK0fJQ<$H"
        b"C=7{VxY}aT(!*-HM(~y9Se8DsJHz&wv6Jk#mt-4)s*nF8L6FhHG94+V29TydORHqhkouW-bhjtl)f(<dJnU0$A<|UV^6IX{tl(}$"
        b"rvDAB=&MSrmiI2)v#;7ia!dP)TsVs~?fZ03P2Bu=!lS98YLT<qbZjcH<-^onD-pN1G=}@9Tf##*huTqd8t-}-{c?>0zQP%{&R%!b"
        b"d<N!N=cO$BdC>$yhptQOwC2*gQA(O?2e|iI$V+`L%94r!ZosVlsNK{j!~1@nPw~z>^qbjCEa$w=NaV*9S#|^$WsfPPE0<g^@rt^>"
        b"?|fIQc+%dyAYt^5+Y7}AW9`@Uq(h<Px(D}m`ybBJ#a~|BXWOS`7Ur&ShA=NLP-Ry?gl$DUNwdD#*dw8@bvCpz$D(54QcbV+u=y5+"
        b"`_VltZw?5Yb(FPW7{9dOQk5^~tI~PfXSVUeS5LE!b21rGquPg`F_cq?$tbr+O79LwUq;;Tct&-Pci+Hh{9+&!ZYL+wk+kS28LPx1"
        b"&&biE(%Q{rbnQ()_<uQ>8F=UM?dDBe(;oNV1Pc`wK49ga*5QC47Smtil4>9?M^t@%G!$sf<Ht3^FUe!1!zh;~-|WEjc9m@jwYj9+"
        b"uIqZ?_)z=4R>ynCmk`z}c4>3>Mn*EPrz&cv7K6!I?3r6)YoD_h)bzYK694ptjPk>K?rmZG=Tb(8U?L{c5r>;!Uf|+7ARAMgsF=}w"
        b"FwMqevNQVLo~nzUF&+&cq5>-yWk|EHYwK(96V&4)MqOY0ttJB5JL=sxXjc0--6VcA+*rTK9v}N?7CWr>M&6g9=?vdA-%nE4JK(4r"
        b"_;iQ9aj*7Vq4`^0n&{L9Rnd`}6lq<Fj|j<qdAl_JX^x_FxL#Fr0VyhO>-@;GZOHTPPJN2|9a@V9-#ZS?13?Ce4Yn6Hy?u5#^UL=5"
        b"0=E7(Ucb4=lhcVpy&=yF;P;$IgwG0;^U78|W$k&rlioHnEoyc9o|vY_C(^TW@qxD2f|mK1zD4`@66H%6+D?~twOX|AWM<c(eDYFH"
        b"OxH6f$^6b@%_~)V^M`hRI_dUx(`e#&@hguyQ6{uavBF25v^#9LxXq_ih|(!gQrJ=9i&TEof*?hS5-vv^bAQ!)Df6eObGctDMf)LF"
        b"ZuJUEeAIMG6MM^`NG|9lKB~E!?0d4y{}G>n4@g2-U7J0It8Q$wQQW&qE~a*eP<mNcWAnWivsI3blhPkdw+!F6-4`C%_NnB4*xhN>"
        b"S3KL}ijrGnBZS)6;;h(j_RlS3?P?kLkmC5}wGi7~Rjpb7;|-ZcM$cKsYJ~?%-p=S<esjoF;~6(T5dHEqYvU8ezMXN5?yfJB#5&DG"
        b"?HL`#1xd7l!Ix)*1ZYy>6oV~}1N+8y%FDm4zqLbq0Qce!>3DZ@AmU0uPz^_q>BTYc%Xi+0y>8NK>>{JdI){%)a?I}RecCNRo}s!6"
        b"T`0fXB=s!eiqlK>W7n^Jy6;NtuX{LVh;@79>3AA=QZvBk+nZ3!73k0)IsYU(;0>{sS@H_cu8dU2H=hkl_wwjpfBizwP^%L1X_IW7"
        b"o<7sYR7`CtVzT27u4&lcid2a+i<&HT<JIf1Ia*Y{*!jiDW@yueaISib&;LB(609BM7-cA&H+q}a@{A^}>S>-uf$~)_5)*nfwnpgl"
        b";mP3E&%+F4puLh8>_+lXmfIc!e;4w{0%wTc7mqDE#`W2K&Iv9hyc73qPWH8*9_OH9KeaJ^O$w09YuLUyMEdODJ5J&KSde4;%=3eq"
        b"8tIze9X4u=aRuhft)6$gjPkzZRvQW_7kT@fWo>v+GkU(?CJKN3sl`LA^dsA-U~G-u8M)fGXTvJ`rZ0C@R?MaE9C)3*v0e?wNZ3ns"
        b"xpvLXOS~|#rc10{n$agoi+1S0R8ce!&D*9`r7GF^&mrlks&J9sPEt{1_s2^jeU-0$`o{JAEDnb5*V}41e!ogjDDTCm)Hfhju>7$h"
        b"@&}n#-~DjD;E~AWaq$<S5$PNA%y<eI|D>lU9d|)TC>0L!@H4^F#K#3c3MGQXQYU&e_eN$gD{HyTe~fw(ooAFUM0(4@I^Q+MyL7T^"
        b"w{_8oRkmlqO}l`)jcMUGg?C+^m#Y%naoTIE_q(riUP?^)btyM6e0s3*a^k|t1E*u}k+|z?D+`r4+l$)nsy)5d=InjRsOI3a4-!FU"
        b"^u|oudp?Dwe!|SI6j#x*U>WAc_Sauq-ZnqJVYTa@!Be-3n@!5g((OGY+?%9K3eV@KiUc+sNpS3Ml`)X+d=b7uxw&<Wb_Nu2J&PxY"
        b"R{{Z831_wX-$a~L7eq4KROZL>MkQ~$(8qjEN8fBm$zH>&?3erZI=jpJrgd$~lYQ&el>cSypa3-+dJS~>et%kRZ&TW(?T=in-}dnP"
        b"kkxe-PB#*FzSF5S8bc1}@RZz<+6Dj2_H<b2)uX<KGvw_lb9E}%)FlZeIk1oys8~fTS@|Dp)pDDC9&cD4iC9<4XRAgIy3k0wRdF$&"
        b"7sT}M`1|Q@VF^AVjy-h}x|`dDJlb-80X~?lqH&PU#`Dx(-&bs)>0CXa{aP>V&C~4u-P7$MT9v)eU(N(xJ_bKFIOHDgXL^DAVfW`L"
        b"*jJ!h|4RfevErlCn`c7B?D6Ce!Vh;(Y(;S#@VO|;RB~TBFM~Ck^nTCRK$8~A?ykGW*C#u>WewQPum+L`zTC7M+|B-;|Bl8E16zIv"
        b"hSX!$&c|&9G?t8{%ri7Z_LLZYQ$(1Je`5)0@<mDISC2auU84)SC&INCJInlpErmZGkT!kp_fY*Ny=Bkt!-ZsJ#l1B#L8Tg=uC%Z{"
        b"&&jm?Nwbx*6PuiG9<jl3+-qGZ$u%rREbSXGpRF&8ccq_MDzidm>}@qI-ls{8?wl&$a?JK*aMhx)q1RrW;Y-O8b|<z8ltp_YAyKyF"
        b"+j#FzTYCG^HkO}~n-=eOK|c-ZD86<6U{~wg4X2gt-gaj6rHyYNJoj2y=*VFyLPDz6N0{?Yo8g-$&Ct$oC43ip-#l7;C$7*FxTLaq"
        b"3rK$qP||7w8Men-vbIaGSiOAhUTxj0bGJKed|bQ6FLcVyO1-pf57+k7eoA+|BQ*L{B<EfhUWtvxJRc~4)01u_9=Jvfk&Gmbds>tn"
        b"Hhm!sGj&oPqL|XPPt6xg&AOSicZsLueroq62L7`p%219OYm!B&->p%S^TG!ywXGZ!C;+XB3p;RDK=-&%w&6~pRH{%ZxvgR17N?Ye"
        b"yR}7Ys$z7z)iG~7(;!vVXFQ&YwmGQStO``|)j)mKd<#?S*R)z|C-pWlb1()&7>J9g{-~eTWMbElYSSEv6r9!R)K<#e@<{9=7^>iA"
        b"h!KYx*tIPQ=-K+9dN%+8=0!r#!AKYz63$*zU;s`&TC0H=@PT`P^cnKnp>YHbejQfL^Cr2QUqaCgowL+^Z|P75JWET-e)INRN|lz%"
        b"gb=HD6Bi(*r%krLWXlkcCaAEf(yxTLsPlulOn_D)*%3brIhT_xW?Ez|f`=(V?{b6+WJifDvkDQ*!6wCbfP~k~@=wCZ`5)gTg<^*y"
        b"d8t9_7GOSZC$wA^Gk*ds;vj0LOuw9tdO(QE2Ef9vkc4D|=WpX0aG;-vydG_Y)e?=4aW(IkjmKERT-3Jv*jMvNj{6I{KSD{}ksZ>o"
        b"I3aEjnPk%@6Cgdzo5jv@a;n7Oa-n&4xp9o6)5E3E{rBZ|I6_bFQMrs4F5+do#yI51EwNZ06C!45?|uUL$tJSc>jpP|>bZ;s(a>Y?"
        b"Wh=D!l(nMF1)IHu$3}{cRIwVg0IlPZWV2O1n4NDcg@Ci=5qH@~;Q?dY0PTp+4T!3AP`1WblMKADkhm6Fc3*`udxm1ez5%vU^<IuB"
        b"M^u<Q2U>z>YfqxqZKfMBMNIrKs+p84ywQW#4(nroCHA}{c<vmLcAxdVt4xT4PcDVh`$8Wtr{G%;h6n~yd|4U95O$1fT_a8^$wO7&"
        b"U?eUXYFe!50p<(Or$vk0W8g~rZ7V%7RKQe>o089$E{=>>F)(opb)sRKj~=lpbH-oOI1($Zr6B-`a7rjN5aQ%znkb&y@io#}k&NY`"
        b"1FWQNas)6K4h`C%aLiUk-kJ;IE$9f=in#Q2dK-pYfn7<1XPOi3#0FT~M{f+cFQt#Rl=8wxZ{Xu2L7;3Z8h3PfVZwZYlAeV~Ji}Mk"
        b"%p4R9mP50gG1Q0qiGsB7w$``C&aepfbEg%;z^{gwR7mGctNOH#0?IUx%dQprA$mSf7T)C9=9Cg%p*yG=$MAEdpaiyTUy6iVVV7yd"
        b"VAO}Ll;(|WXO+}uoc&ywWKm{WRxVsGaku;PPTLBOHg@B;DOrUoq8jCup4%7Z1Vfm_!~&=UFK(5yAd^Y0Aj+W*=Ud#H8G10YKyd*a"
        b"n={Y$A?pyzDYv0*iThf<Y_*xe-a6$gv{!=@fo4U7z2faT96a-oa}mR4J^Uq6(z9|8SxG+c+-XHKKGrCcs-yN-gOVj&BU;jLp=_#K"
        b"jc81O2*`vEky8!&B<`Ezd)4fNSDaYc{FQND;#nYm3ST4TMrDez377pe(R1--uCceMqul7k2C9A-u%+*qZ4nhZEKRVi@)?ZF<1jv!"
        b"A&w;y`IwclTQiW6dO?Epk#5csjlltMau#Qryw1ljAu7Fzij=gS6=W}m$YBqixGi2!;?laG57C+=*i#}*G!Te-=H6_X<YP~{@0{s#"
        b"Jky3lnB;KDDl+p1U}6^}Sjb93!dP+jp*EhlLm^19jB3!S68S7iD~`ivnt_`WrO4uHQ*zSAXAfGEj?7G`9d(J40_AVcy*7o;wV!kI"
        b"ofN)vnhjaDIf(Z-LRcu184Eoi6)q>LT<OYd#z*m&^>Q3F^({E2<!oWaq$1CQu@pjjaWHeJV)W=kcyCo5lk!IifQ<ZP&1>eC1T$9I"
        b"S}2rwT}Kr`J(1JI0+!VB*%hF9IE0_=k%c$Ft}SrVx<#~zgRtQof8j)YDw0li{=z?kA$(x+us6_5_np^0p%|m}(i?EJ;M;zSHj|{c"
        b"pF=$40+s;XZF>NU2KddB>ZMo@ri4>%cu{xzPf}qOW_-ojy?Aw;J4%JgUxr6iYeMPBDC!W1Xso16l)Y<8gSiQ_C-I2+oB?52pq}D2"
        b"2lRq<WB94QmB!6wii}7&9)a~c#(v8z8)lMy4a)~QA=#tPDj=k>hsTi^E1E~PyCF6e<if|DNtUd(+NhAa5!Q{BCu{)~V6FC(xO5RJ"
        b"%-g`^fTIt5;+dX%t8zxCn@O_9(4`bvM3}(h08ua=M6}|)#b>QD3r6CQP$Zv-EQh`r6Bo^dB(@!fV8db{#4>3QRuY6LL&HfTaR)cV"
        b"1-_@m1o(7?KJ`B2G`Pu^Wq@qzSzN8jn7be0J0?3Qd9u&1P{o2t&i?j&&ZX!*Y|`g$miqHd3MS}XyVc!K^m}qqJwW-I)llT{=uF1P"
        b"Tnv+Y`GpeRZT1sxlkxG#+ZD*2O!*d%?X|0kDoHBw;Ml8s+;bcZ(y?%diM>}v0v1Aw>jW`2aFb?7Bc-wg80kvD4g|ERhDqBuHnhl<"
        b"13{R*dm3S^b_W-d?4qZsxTlQ+e+cz1VOySnuEx_%uj*7-6Azj3j45#n?413qslwl9B-_HQwp9w*T@44n5O(*#^*~AFIHNG3X10Lt"
        b"2M~zJaRmpQn-hz5fK_&Og(s)XoDTLhKh!`TX6aY0>}^Zp(7|QvL0EJ*OA6cgdJe;{>VR;uC9r`EeykA6ha-wXP_-i(`P28Xq_PSg"
        b"OKJo&Kjp7^HOU~y&Y3(c5~Ue4vl$PA<<ESDh~tF-b`7i&+6PC4FoH#851<j!m&gIN7Zhxjj9F4WbX<s?kNt7oIiXsL%A4NJGX>Ki"
        b"&%~9>uIK{sxjYE=IBri9u!1nF3Tj3VAtz}j8}sV898Q3{*qoOW!%a~IjF`X(a&#^Z$De2lC8*LA$B<zdHiBaZN*>LMrYQL!Au>=p"
        b"8e#Ra*()W(wqM*&8iYK8QqK}W6S5O>2df2ReTZ_A0K~|}Cx#75bZCq=szFbfXwl_4)im^X@hUqtaEOxCgAdYJLpIS<a#<*-R~R8E"
        b"=Kwe1s3|9#AORy!_VPw>6Y&@lE4w@a&87oqcE%wzVR5$?YK>ow3P8Frz9aUMM5(b*{wyz!9`QzRd-ena#;izP2Ytq(eN#^}J%^tw"
        b"E{2_=E(v{pT8)p3`5cYs#*%M=W>fPOUg=Eyn^<nJCPxcV+L4PV_V$>s>NWfo&WUplNh49)sxDUOIY(2=cAHFdyBQge@+o-D`<8ie"
        b"E^4~C+hy8wr;vz;?%lHwNN&sWp(Og*Se&vGAt~Wl78)EHlHMrR^NX}F)c24%pf#G@RscfHM^`=N_7jIk_QmGxY)8BG)rjG6M6@40"
        b"hG|mLD%B_N6d-Z6MO~eOgEefE<!GH9LpOhrl!KBx;=SwCSUQ7-0=IG*f00Sp(qL^}mZe*akMHyb!A%<_ujpF|vx>+oGBcN44+m2P"
        b"K=TK4FB~>CJAmr+<Bv|dk$%U9e2c6_;bxM3DZueIb=;v`SS$~SHQVz(sz%a4ktgIL9IK4ui0$OvZ2{Fu*20?eLmks(PMIY{q)?6I"
        b"G;FnlcH8Xg@$w_%f<=y-MxePz<YmrN2)w(F;-MsV2rG%G!K`v0N((~qlSP@##aMaeXbd)~XM1vqF8s@$5LsL4VWsQMwNW52%)+5M"
        b"%Pid^l{=U2>x)yZ<2Rb#-w>U0iMc5erlW_THnL7zd<?0Ze1uZtD1S!B5=N<>3F6ljU4^$-*uEbZCi@y|NW^>&N}1!Tc<X2UKqxig"
        b"pE7;d;&P_Z*Nr?jnNa1|Zm5q;y2xsnY+!O}lTNb*dy&6cx6Aq0XF&sdF<3HvCrMpELE3Vf#Nay7#(q+O6VKdhW`IWWoqYJ=hGGRz"
        b"yV{isYmh;%Z^Eoze4Q-D@rsSHu4H1Q9-4Yz$({F5Dl>if8Tqrr*9sh>n!pwe7X1Vb^matkC124olmdTF2_<M#L-i~c7H-Ii&MVl6"
        b"@u78Wmy!*y+J0BbptR^d0Vg1ay?IwxSRsJNYgY<&{&9r7tiG6zKn#Y7HW9Sp4nB$hOrmH{OvYB6QUWiY<sI+LGw0)?qGo5QblwOm"
        b"M2v23Q0{4bnOn4IJ3e!|$;&v6f>Vr2L_T_uSoWSU1$(HWFQ_7|WNnB=NVk`e#0uu1T2C{e4EiBn;axVematRsoU5VHLD1b~w@eF8"
        b"6C)-99Y-ab9NVw`$V#EWja76L55ycXgOxgDJ(WZb<Oj2WDD1o3ap5dtaVHAGFO-R*(JUNt<GPaPEKH#HUCLw}ld!Ixs?I$oRRT<~"
        b"XfeEkjuuiPR9Q#Ge^bBuIWV0S<7@1gD8VhJXhtM*7B9vJK4CFZ=EK2xK_a9y7l%|dyXsQ7J{Kp_L<x=q!%#eDEPPn>5PE2uBZgf;"
        b"8)RT7n!Cf8Ho4(+gO|M(^3zuHD#p^mW?zCQbt`U+m`qH3ufZeZfDJH~)~9(2=!_(9C))a<eID>^yr99U6C-g2j^~}LKR6SB9S{Zh"
        b"8>>f%S2#7c3c^V@)fMxc7+hd@wWz9qc8;_Nb7PIpgVXRND+2|XqqIBYlDZQF$@;>S^KDhFfRF(OFMv@~;uc7=13$sbA#RD83$Y_B"
        b"{CBi$i*tyw<dpLF66p&t@T@`Yr>N5%8`x=6I2YL$@a6?}A4hf73b8rwa)<+#8#ThN;FKX2CM>3@Z8yr2pOj-FSnm3E2iB%sTm*!s"
        b"$qRI72gZw{Fm6VCB0^lkGUZIEF;SMr1RWBQ2~J_6HV`dE906`#P9YI43r7J5Zo{!AE+Y?J54CIeHhmzS-A6}VO2%_3O9UsKj|?iN"
        b"NamSYJF{KZk27@~WEh0%d0HZvRZ$?wn>sd5#ogQonpn3Eh}|<}Msf^MUnW;?sGL=KYW?6U9(}EhZ3CQWaNC%0*e73?cUZEZ(Lg6h"
        b"M4DNPBRAl&pm*j`Yp8~}jGmt+_tqO9l=t#)N^-4r{Nf3-8@A-ivbGmW;f*)*!$ba&F}r^tEs~uJsmv60rW_R$CGE{Jud;+g^D)Et"
        b"5qOp=A(@akKT9G-oeN2$#Kr4eI)Jkqce7^Z6QZ*j;&yMy1-QlbS2@^n^OM21w4TkkK)zBmp*8B7rviO8qHz2|Fg2$xV6(KfAq8ec"
        b"K!d3#rX(~zU(gG-*;#c@mLNB!=$IIht%bS1XOa<Mq7;L3KHk4iDc>{Q36|PUsMu~StRGBe<1p<K)Ts|;7_%_x!h8yKiiu#qYObQ~"
        b"q98rAtO!|2%J}(&FrFkVe9DcwJxvdV!wVnPL8czg;l#lqN#<<MCs<~jxbgb@%%l^{ZaSMSEvc=I2>%o^iyy0UZPDn3P0r^_)Iby>"
        b"?bOB!4pF)={~mt<Ln6sS<&Mf=<SlUl;wLVi3H!a%7X`UDR|4vy2G~LgM6jzSEKFdQLzSnJ>H&#l#~ZMI&7d3*JdIK|6k=meJea|X"
        b"%&~MfdK|tFroYR)4g*F4004#o00;zH`7A%+AHM*m<v)n!Kg+$qx8~ImD-Q$&hk`&b=t}$Y2l%yjxdHh-1_=7C?`O}qXkZWo{B7d5"
        b"kzmleXQdPTZ42K*0_&!(ZgIH@{CoSlZV&+Zvu||^;I&bpzYYTZJ?<~@|BJpqA0iaCJOTP+Mewh^OaKhA(gi>P;EzR600;tstnXRd"
        b"G!(Qv4}gLGa!xoLyo}r5whUi}c_kk3J1~fqyn-RC9c!z6OF8gI?v|UtKhCmlApind4X{Q8@Haj|e+~oI<^Z5IDuI8j3H)1h*Y@_y"
        b"F@XOfH~-bcgaShlkQHjeeqC+_4jc*!hJFJJ{9CS<heDV^P$XozeTDYx#j^4Z0kF#?f&UV1?N~4Xwj$kS{r+fQJ39=#+`N)K$Tty!"
        b"f7Qq`7huaYfdb!qe$x{Gf}y@kahYqs;SBknH}KDx>%3!mq2(#iA5#JF`Yfy}8vcF3?~}pnga`gE{J*4Zd4&}U0c-04zYO^f)W1kF"
        b"_}dYHRr&(!hXHHyf&AXMN<Cn`z<|He?oYS*=``TKy9}^i34b>s@W19c0R9iy_!lsM|F>8D8-@Lc3IhJ!l>bj9F5A@d-2wc_(6<K#"
        b"Kw;ly1N;;}46(uo=r4YU1XgadUysWSMXb>7`vtbDy=4VM*SikzBbCtK91{8c(gUFDRza+|`cE%i4Fg>b1^yctYr<S{;Z>FVl5gNw"
        b"-(LQWfc%Cg81&r&01)^;h5gqi=wI4@V;Zmy^IvxetiNM_-~a!THUAgm{`d0;01~zWBKUin)*W;C7aj%y!<UV3#jAf<+m8p%1O^bl"
        b"Tw6b!1_WDnh85cf{ZXtiuSENi*7XJn{eBq(>(cQ9W7u~$S-vFJV!>8(5BZTS;Cp2T23F+&taCxg`h9=<fmlaK;9uz%@-w%<Pp1U_"
        b"m<0SMxdHy`Yyp4SCk6sWKz~^254UDs1_-)b9<6h33>dzA=d2}RWda%mM!|k64OlaL<ZrbldZh#Ui>ja?<e&Eg0RAD#HN4>8m;?r|"
        b"yFdXj^qU!gf%QCEtN&J)`Bp@Le_omEfPno`2&{x(E3ba`{7N7&=!a>pWeQlG`#a!k7wzwLG5F7d8u+8-7fbs-2K)!Fe!pyh|3cir"
        b"|G`lBveJMbY5o3+v#bipDg&0uu=+0XEnnY{0sC3Dt@q3y`Gc)70{GPwzFkzn`uYvL1_tn3Ed)S-pD#nee{>vR?Y-<Lp?~5G{Ofm~"
        b"e`|~&)Jn*ob^S^NmT%Dg5)8fq1_ZK>>uA_-vk<E={(u1WE0vdh4Or*8>$wK`wVM0$(7-Q{u6_RvJP_tvl?nc#?r-3uz7?~p5ms{u"
        b"UwQpn%M5JwoU2Q%y?%k$KnAa64Gj8g$^L^7YXbO7JqiMV|A6Bw_(FbEuB$u+{$j*f5Ofty<QjFq4}-496!PnW$d!DqW()jtN#K6~"
        b"xAy5n",
    ),
    1357: (
        [22, 56, 64, 53, 31, 13, 3, 1],
        b"c-jC5K={9n%L$zP{nw!utSKl9UuQbUTi?F4<t*!WwjxkX!&aqAcU+S*xGxOQ`0nralEHbuZ_M$Hay)E6XJ4Uz())f(HbgPN$#_m%"
        b"%H+YmPdQk#%g_E20nv1-*-^S$mJf5~F(NaQFlJK3-XEvJ&G8P)0dx_iz>fptf`a0%=PRTu2J$kg2v@ty2<8KHGEkS=tP!A^NC^7@"
        b"#!(z}RM7=(G2_;ce&f2Nuue$mald<{J$W@wHHHS`k`I^c6M<AjjB{jnZ%|Tp)Cmeg+Jo!=5%_eZF7ZU>5nREyeM6sC9PlECWMRg#"
        b"Q}RTfj_ai?Zfn$$w^axj*8d)?s7Yj>R=lzY&~9Z<*U;+Z`@-W}IB|*~YDGmvztX?Cxgs80_U8+fwUN>aGI1#qQLnE7FW=~SaYPIG"
        b"&Z8sfGwHT>);bA$DmCQOq;*nCC+bsU)#TG}CQ@!0K?F~27>zm&Y_y`m8|9=Lx7(u;9W6OtSJZCkJr+FgCL{+pVJm9NBoF4&x)jRT"
        b"BEYT3XuX3dt~n=#ToCF=0724U8~gE}u`jjTjCZqVCG$xq)M1;jyB;o;0sPaTby<)@Y^EfR80{eikUz7C7P&+-FzlS<?@7Z#3BY=2"
        b"qy6pE)ts*u?ESfk!#7l%+s+f>h|Zbq3wJfRD*agG&BI8v^q9Zp@@|$Gc2W{5=An@7^9mDyaX~+us+Y$Gd{D&ZDG#D&9|6)-65saJ"
        b"PA$Cf)65%9W2J=#b~XiSBgUXio~Yej<n2bazz60tozw)k*73Ix$=2gH!};Y!pN+t^yO`pMov_69G@DdsupP8mpX(QUK5``0)8M1v"
        b"hORA6#^DVh*8YJz>G#ae|LU&oA$89iHl?IsMLpk?^|B(FG5o@_&0?HQ2rt=E6F*@?iGVM1D(V2TD3-;8b+6h|d8@?>=uDFuP;U$r"
        b"xnZ1^GAk#!@D<DLfiJmI+nBl&%&+0T6)c^?tAurAISDj#pCPmTkB}#^i~oK-v&8l296aP65U_hWL<QH>LJNJR)BUA}Q;ju3UI6?S"
        b"eZ1DbqqHep)^EKThGUKp%+%^mS6JQ`Jt9Ufydes&1D|O2o=?+-7+Ir&(BRyme#MbdMqioWcoKp;_66Z7yCnvE9=qF)++w%<jq#oZ"
        b"_54Q6bhPq$8#3E=76gj-RT@_U*P?kCMOSVFCGqheC*vVzwI%y~NXx+n5S|sCJG*<x_j%o%qRdWO-*9rS4xQ;@Y@2@cRsp(x`;lWN"
        b"8G7OIue-MC%Hht##*A8l*awmG5DQou!Lg3MDcwIE7EIl_fwlCl%8wm|9L)4N%Y-hLf_NC;<^JuY;J>z)#*TY}a;MWUcJFAijC34k"
        b"<z|jF!%B?CAdpswU(%URE&YwSd^v$P+Ndz_yQ0)ABapx{QQMA5ijzBNM4nn4f1xC&@ee|o)J+zdh5X%0qaC2p%>9e)-e%beQFn~V"
        b"R=AkAvz$tw#Ci{%M5@-_!;2%mPpMhvnGfAelP~G3mb3E(hX$RROCZ`@`reNsaF0tFqKWQ@rL-dEGnqsN;YQ^ri-;K#h7>Kp6j8`v"
        b"O%T7}84ZBjAO(W@1usGv;^m6+7^vcFOYFOVQSgpQHknYgUqJb+6ADj62xR$OLU;3*t$t<Tq@g_F(76>GF}ppvt!hAm1(YCW32?r4"
        b"muskCs9KgP1^=UJ908|53><;n5^Wd{k>_(x0N0zFkkFBa6ld1Old4fnk^M5RrDKWbdFr8x93K7l5V9Rlu2Rps&*C0;6afa?7U_)j"
        b"nU(a%LZd!owh`kS95}T`2Fs&#xp;7Vi&a(eMMj?IQq+Fv5^YJ&_G}T`-udU3t6if@-hNs&$VZ|gP$>lR`%xSbrrSit=_=TjdD2e*"
        b"Ukp+6R#>$LJ?K1?N+oApd#uAK?tm*kYUSIq$?zwSe?T<ysFp@iqSDi!+g9Wcon*z67Xvo*Q7eKt*QeSA^Agws>hWF9gsZ@pMF+dJ"
        b"z<W!HO%XY0;C#TfB`^8Z|6EeV&X3u<z6v>+9=m>ogFLqrt;xvR{<E7f_gE9aaGzS}z-@aDjt<}gekVa6*)vcqvh~+_qJU<c@71v2"
        b"9e($n0WWCW{3?y{{W5wSM@sWkH}}{}&dc1L21TeeZoP>YMHjO-r`c88iqMQOHMT}x!$U!iWwsY^;*P6$MtI+k-4U26ce_7$zov(c"
        b"Zs;6uxj!tvTrpwBvkoZZcTgZKIJ_?S6)S_~AuMtlTm{E$OlZr%CFb7z!h+PkJrv|GC6>S%t^EFH4XlhKC^e)#5Hr8^FNU+?d2al|"
        b"OA_7O+tP`xB$mlypU@?Hv5i=dchHdB*f`D+d$d#I(Sr3PE80G+&?7tvd|I}p4Hpi%6P(Q?wQdM*7stb;yQe9Rr|^Y0Nv%A$XPV19"
        b"t8~{k8yJr-knsA^ey%ZjDS5_R>8x)$Z>nSsurs!86^Ayb(C05Y>s5~eVRyMtH9i#GK`U|-hn%f1elF6tw5$JJTx!E4;3i@lK612>"
        b"Za#M+BR7T*O^e-%d;5*TH6ISf5=*uBCC;5MoL!Q{uW2^0slOrMHN3jtyUDI^a@RmZFa9zd#oK420K(?3JEKXXxsIF7c^Hn%ZNn1="
        b"iN$jd2xTtevRYxj8^`?s;o80BqnAw71-;Kj<B=5@>$A^i$VyQD+O8&ZSU0-;Mj@0T8@`CR<#ygA_lFitfXDV(GMPzF@knW2B$t-_"
        b"nR>RDAmbqEkvdl#8c4$-Q}HVsYQyEF&|`iv!a2M5z$RgDz>R=jOGkRKa*(x+kZ5HY2$THDpK_)Q1d~MB3tX`26&Q0>Ty3#VQoCSh"
        b"sYUbZ#LU-welmx>0d=J>6EJwPpS7Z^#RB=$bl;`23Us|>wJfnw=XOV9=fl666_!z7kw9jJEZnC|pOcU|0Q;q|%#5cIOKlshv#ha%"
        b"r5vtQg;X;z!%UdPl1Y^l&2s?0rZ?wBvIM=UReGbOBB1PRt~Az*fi#M+czimaXZ2fg`q&w8R}m8WR21D@_LSiBQkaIqRx}2RX+sme"
        b"e-BVdLV{rRe3(S7z%mp=Slym3dUz%!fvT<eu&Kr(!y6{U?Fa0uqUZ4WPSYZ769Vj-Ab)**j1t>{o#FJ*ytR;vNCA6M4^)e^k5XNM"
        b"@bbOeSvMT<uIFLC#vLQSf1U)Cz6fBA3UK97Qj84d8X-_!!lTq;;&5U)C$6PhY0djT>h~NI8AFK~FRlYvq%{aIP{Ep4%B69tOBOCV"
        b"LC|Rn`jM0Fx@(e<#-ltf9dj#CFXa|!6_0);|Iga-zxe$9M%nFuH#wi5_Ovlh-x%J&HHS`NJQTZ6j6g-3?22!q7^$r}$;biTr8XXL"
        b"6(Rd5L?lN7G+Buo$hdmH@=f<xt;Yjws1yobCi$OIs5kvMJ0zzQo>>hrLjMa&NE}c<@5;l4`%92)nO|Qo&%WWS>KSSAgK03d4vF3d"
        b"tCRl~jIhLCg<rOyP9p}sMxWIq0&Re`{o3C7Jr9t_bJBUxvsZp6cE-S?JW+MyQ<6LvpJbtobs*ylpA^m)tLeSJ7urfa3Pwf)uNv*j"
        b"v*rHXNQvI=;Zl6-OuncI+crcj0sJ+sKscc1STrW*8FTg#B!Q=XuXpQ(ffQE`jC7w}mP>k*5aD+RGhj>6pHy510$76<^I8i-*1)Ey"
        b"8O;V)h-UWf$)kVeT_q{bfFdCpi+4TDTF1-zae_-H$TTDNa`vCm`~wpMu!jUSF_M&iGsV3qyMhGY5Du^?0AGSUlb$$(-u7_BM6(Aa"
        b"V2_WPH~&6!=`eaKN=f9_wg^~PMq`->Ty7Wex}-9$JY`&cK9cCvfKvb5aUYz-u}P0jD}9ouu5yI&zJ#Q8)y4mg6fF=GdjS>^(>(ut"
        b"gtxL5NEDVxd@UvFSYn_Dd2+;qoF!{-S@9y_s~%Mkkom}ki^{$hb?tIFg8%Nwe`*Qb(Hal1=BqX!thLac2#=}>I8Z2*wNM5n!>?}$"
        b"McXUHA~s5(<JV7z4ztbzL5Cr0@^dt{rffaGFG*)Mu=Ci?+!|Wl)hecB(=|@oo<u>g)ypx}Ul?*I9fgIVYx<$OmH(<?<h++Ey_s&!"
        b"{Va^01<N5S_KY|jc^9pz-81@osQ=a8Awk}|6i?#!ABtc@MiYJ$f-~aMbpfKzYUH<2(|gjOY#Yq8r?04QN8cO&`LsL#?(lHkC#seH"
        b"P|5>3cE~u|q>JBko2COJQ$DNSU;()yCKCtkI8p>~d%5$!sSUmnRUhgC1OY|LlT|jbl2YQIMZ1%8D0Oy#WM4}(ez16KGvz4q??OWj"
        b">4Q(~wjD}YW_I4j)(|JyI<frSD;f`P!;6Wn*OUiXxl?rabaV@do9p@#%gL1KyWm;a^dTLIF+x;Tg^r^D>p%0-X`~BTk!A5|(Y$31"
        b"ghy6+XXOueyci`R?Xq?D-xUz?@HDO-3-e@ZV@|)S7{z2o-22i&%eis^#Eez?vmqmczIzbRnH!vQ>+tnoe@%3e&nLhk7XK6<uazUH"
        b"d^ygeYqcIo25X76S1I|H-KV9b3p`Fgb~5p)ikwBA9c-Il;GhpfifB}vfxpfU7V~J`vX2XqJcE`SOOBwaweqChhn~-OwkP628r9}M"
        b"=Ao2^hSUtz8GudITqLn>d+9O;c;+30(tw_jN&na__|Et;29VSf*10gK!bW1?87xMSY6c`O-^$v3nh)k_m?%Hlry0Hkp3~{F`gbi;"
        b"?3w2#cKcK1KF)kb-E%hdNwd}Orh#U=)#hV+l>!sLyXqR81jv-Ey%^MhjUss<rSO8}20x}w)LJTDJG%)8>~&eDKGgtQbopbi{C&v3"
        b"jleHJ0`3GCvFcT?DNM4ML!&%F{W{70NnCwDuzty=+Ao!Ojeg!~*H*H2xCxTH@AlL7PcETHm>csSXy59Z3kM9<MtH3vHTQ78eT~dp"
        b"3c-Q2aM$^v@CXhjj<XOgNE8Bmkr2G=yMN+4!A$?`7~j$C1O^e$1|iuZ^XCSTM7~$_Exh-Cq=+N^g@XkfZSfhVI{dbyi(#SRsWmmn"
        b"e=F1u<Hz6rWS3@RfJpV>#^A~5m1f87=|@1PK1ohbFuN7P?bN*Tez!FphqVPa@}_9W&P_#yvq#qH$<Q>aSV}N5&}WoBuw)jJ2??3T"
        b"0Q*j?x;f@vzGa|})>kIoEH}-a<B4Ai2*I#SgIQlFHYG$GjU@K6o?l{8d=>{mCB<Ihf8l?Jz2m}e_22k~C$G`9DZbyPuFB*<JnqbD"
        b"|0)wIS5u5%0kiHfyKh^QXC6O3{<FZPUk`ON<z4vk4pkbuL~$JXmz(;CG)}{oSlupO!rsA$tC~IFEIwSMTxCxJ0$YDH^K>f~m%0s|"
        b"r*V_ePtKiFQxMZ|H!e9d<SIh{lfXb*Tx1!F_oT-Np8%sP{AQ*!Y>?HoGZWBH3Nt$t5yYNsw<|xxjg2_O$BbT^M4_(W4gQ<m8RC{X"
        b"3FPKUH^!)@xe_S(2G$+GeIIUJ>(g)CflkRGgndZuq#!Zyrb|LzfW9LT@<Teeb%7Sf4G^*%r1T0_Yh|S&Aau^$sZzw9e^ht6y1Z>O"
        b"S2bw(eDW83<u=vO{UsKr)@)L!q({2XbR{4gZP0tAx;RRA12Mm<Y9&evN^UN-ULU~CV%1T3_lz)K&hR0VE60+dr%BZU%BaLud~u`7"
        b"t0DW2*aFbSn{xi{d||EdeC66zuw`=Nr`?k|z$2{huqSXIi5M2TBfSDFw)m0D$tIkPgRNHwG90j^ECF{+La3zj=c7U;qN3eP^pfDn"
        b"jx(n~_Ss{<f_(QF8x|cwS%cV+hVma0F=~}gh1zN2Y+AfYbi3KYo23C9LQ`!A#PV8WOT}GyIGZPR$eTkeD(ofm1Fv#`e@DK7)|p6V"
        b"w~Rd<@Ns-wdKLWAN*WIb;5$YL{r5;Vvz-i@A;om<5VOT)rBjJtjP7vas!R+^+=@%|a$Eqg{t7V!T9qP8gmq+>U|5!`|AXf;+GncI"
        b"fgBD~HRZD7;L7M36`rO3y!-re@b@_b#y>0o7|PAMt#Ho{)>aanG}QI#=Paw-)yA;Jwj|i?zT+^4GYNoL9*}wT<$bFWQ~vWtCA=4V"
        b"aB&GoS#V~s&q4cjVz@T$@r$Lojq)Qs<-@L0)Ih8Qti328&3ZZJ>QDZzdXnN#P~RI7+`=>w2-S|^JUV?lZ6+umGK|_++M0u^@fEXQ"
        b"S;l45yxOpU2qZe2n)zdaj5T#H&d6eQy^=VSQlqc)JS8o&Q;#uh;)^klxNHvI^+9@Pj(UdM&WEZO_^lzM)k$GnCGOsoK}&y3Wl&*I"
        b"+3*6=g`d{xFepFb0?_dv6pBrcwZ4!_o^1IV_9v^oX~Q9f)92f7SpTOTQ~V<>2iF_@`vDA#<cKQV_%E@#By_^~wG|+zJRF0O(oOxV"
        b"eF*7+!Op6F%KXx4i$AS%D1;ArK;G;P4Oh@;oqnYXyQ#nP3;ZSa)9yjcn7yu@+p}Kql47&H=0Z!J%)V1!QKcR1gJP3)d+)3jXVgSw"
        b"KxK!S<of5skgLR~ScUz|G`(|82?bhVFN~uA9^PaZ$IfYA(A5Z`>_XAy4{m42#VsAGTE(<7P-y>W)h5k$+GZ~fB8a|zvWff)7jx!!"
        b"=x^dklp=F?;MOOlMDyQ(q%J<`IhL2vV6PW1L1I;bFq^ruWhtwJZ6*rQ0)$wjh??m>>mYp-=rr6lUa?f1Gi9%VqtRg<rzwtBMfOom"
        b"c2{3RVabjr%uNmAl13VGA;Nhh?s2Lz4Nx`t+GY&!(v@@%Q6~&CD4u!X*^Hg5PnRjcL>k*Ts49j^L%O$Jw?Xo~5<OK|`UrbSqHU#~"
        b"=>7i;KEfGF(Nr09|FPVHePH8<)lN(P-KzOJcFjAADi?J5jh18f+>Y)1GcyiJ?(?^N8!?(57cXisCNr-WFjqH&nNMD9a=}bO9J@E5"
        b">029q4YDV3nhOeF+x7aFTqPEe*GfXJ&8=#x+P)av(vrK0WP%?G@Lj+;@Oo~(rUJf8ECNz!%crq`kp<5$lz=U~je`06!vTdMXwB0f"
        b"X9V@$HLx)>n#ChJw2&%5cj?~HYS#p01C>#x={_!^C-@Q-&CrwI33PZ2t;8+O#MD8G!lG8mH7IpVehwNUZktWPl$Ai$c+-pm?&+k|"
        b"CpN{b=94_&%bT1glBt$uaXLcJ!Y1$1NjslFA3mX!+wQ(sZ5|d=Ov}J5J3IXd;{I<GX86j;_Czt9gX2+aCN4O!Sg!1ZM>!lHc{MEF"
        b"<?y#wE_wrZ7V+^|T<yO8D<3O0{}p6^d=A+U1kp3zB|J9Gi4pAzqFg0;zG55PHf4!FF)^OlRrsQk=n<IeeDi*{E%ti7)0LGW^ZKA7"
        b"<YSC<^#li4wg#cXwN|@wb~*m-&ePj*6zLwIC4yM2*29H+O!J*xr%y`{dp?%~f)Ry0>M#FYmeNR^WsxC$ci=ga(@niYXJgZ6seW0A"
        b"EFPozRje>n1mRc|lofz7?&(_6cP!D1;>{d82jO4=5TP4OW!uyI=>^q|F#`oRdG5KsIW=11(Jdv}kJTiz8$lh>0It~=sV}G?P8RL-"
        b"%<TUd<ig(k92ILM5FKieY$1*bf`$;pGlYQPm&k<dpTiMt{V}1tqS?ey7HM=E14=n9dh0pd2vPoNj`U{W&t1kMdst5n*_{I(&OvH%"
        b"EE%!ofh6U=KJFLBX5jN47ib_-2K5O<ucXEBH#7!bcdP?A>%VI{KjFbRDFdI^LMFHK)YQ;#!SHr^Ng<>;Ftr7h!W=u)HEn<a2pC^!"
        b"M7&@Q)_aN6dDiDwwOXp6dAIK-lVyjb*4?|g5@)ww&bWSHI5{ei!a|fsL<K;rQs0uU{Eq?cG@#!TCuI@3BRgfMR?9uDFzz{}LU8ne"
        b"rU}4wx$6Eu=U8}c@6<QZdM0Ad{U5*hWVF#6G~}0BAvMwbCS(Rz#u>1MF|h&UZ~^)LUaU>Djr36@KT0O#PsC(Zc??h1WCqN&%EYgv"
        b"ZOr(zzhw7-8$#tC=&598X<&cFQjhX*Dd~1%u$17RJ=vLnE~6Vp8rFq-WM2Ve8}G>x@k*o|?Esv^S0FmL9(2Xr#pWaJ00N|W6dh!-"
        b"bwHjXGe=CF#?CfK;C#hB;RylDWGUlJpqS$i0_^INVszxxQ5~H=?$v!h^i6Q(ct98`uc4ljlQg%}xSlI~pO=CC&NE3Ob?F1YvF#@*"
        b"*HUcps68LeS$sFL2H$&&TuC}iWZT4YQ7b*}bUmr`K5;mGCRo1SN(5ZabdKzVO>C{w=1yOBizj`Q67F$}0k#6gj`cN<E|@|#SJ)Y="
        b"vn<SK0m!4Tq>NZ8&==~|KsUO)N~cW-%Hg6f#xdr3gS%!<kcA2pHnQS}ZEaxQIl!Rua8ci;+jVsni8!n(4SWYoUhdcsCieQ3moBm^"
        b"d0W>4<?<90r&Mn_PLy+-i-1W`Vd4sK{6|O$>7=WZZ^pW*Aw}N9QiGOUNR)jm<UFuNBmcNAdia%Ad_smv$RkM)v6^G&+=UiH9=YuZ"
        b"tM1`t0tFGUtErQqs&d<LT(|YgzXQhF_LhE~B-<_mN%u4CO%_WE28>mK+YBnW=#Wg~cx*qd)^OG?hk>C_pd+GN{1p!S^Yik~MmlPL"
        b"RLt2aSGAFkaC)wx<eISj9#o;J+JC(bm7Hy6m}7h~zF7Uh{iQZ}ri~=UKvUL1GIws<lSX?3{Pl$5VYcnV2sSR_SCy%)KxiPIT2ec;"
        b"<MWE-2i-+^qCkHLYrAZ3K1F4WxEiEbIF9+GGdRx;iNY%OmN72$+@(!3SHDlU<b~s+L_uP+(0^MjeH~gs!w5z^&wx+QxNj>PH%D!`"
        b"efffx+}mzEn4p*vv{sKPmOt!*Idr<CtqYs+$x{?=@4@$&@8o>KAMc~A)vA;>9jR&t2;!~6<xgM+9f=(;QPd=Px<sTk6C)imV{C`v"
        b";g&=^u6b&J1{#2;_^A_W^*^-(&VX|-lTZ?9Y-Uak1Jt>`OdvE!)6(^Zg9tbBA}IkbGSNsz1aRI#6LJL=;a->l+d~n8^pn3;H6y79"
        b"t`_<rc#+N3qI`UZFuyU|0aHKBU2_>rt59!q!^i1R&@*gy1J0SRd;L8dvh%;1erRGBFFqPI-I#y^6IYr(-Sc?z3|k!_N2g!wbed8^"
        b"Tj-byNh5k3SelS4TQUU)#)Ic%=zG$M=*urx@q2VyS$7xnfLbn^n>u_t)l@c>;mfzCvjr5k*&I#8+tU#3<z}XuDg{s*ED;L)@=*fr"
        b"IyMz<qd5|+0t=MuwZ+$U=-1X3wv&*|6tGpdSgGq+ZoL5?$bFTTc%G)KHGgc_wfpDNd43o|WQ1P^SekS8dvf4Zt$m;x3vjnvjH|@7"
        b"=a>FRZZD01$Ac3wdh|o&E-=;Cs_A$nZj4@>u9N8;?fz6e1t9Q?y3zW7ck7vn-Pi@|%QlANfu2_UU#0a0U-9o83x}oa@qGJ4XG@8V"
        b"0az68QiFYaI)XM$mj9%4^x&C%5naEqgYU0+`$Ty0-VSMdHwERfkbpvvPlRCfs^+o^xf8&ah|G(H4=lMenB`FMC#I=+o`qR~Og&d|"
        b"xo<v|J5M^x$_l?=`Nrw85e^6C@!(g2mSFoA?qfbmXe;vMi;Let6jB!VP@H&)BZG9b4-<#RWzW$!uJ(|dh`#HRsPqK*McDHPl*=lT"
        b"CTb~E(X^6^bt@po)}u9j`DvEQ#IUYIoC-s%^(~#cVo)O01gnQ2W~v21SKjYHU+*geJRGzo*kiu>G$#>O+3r%`ga?ND$%*cpfP(oJ"
        b"Rs8esl0bT=d<p@*O-_>UY+bY*7yobZY6u4zl{l|F;9la#5NW)<vm@<fpfh%ePNtx9ZPI^OvoAaR8)gn8bZUH!_60u&sWfw#XkOnB"
        b"nulTk*|^vhen>BkX$v>TLQox+TWe)ZeK4#&ykH%hcS5;U7l9Ak*Q-tEdBSU`Ind@>Fg7j@<}Q<|Yy&LXg~BNFZUOTMz9n+j$5rWO"
        b"n0r|=q;B1qHz~o&G+w%0JM7taU81bH=oSicx?ikl>#NA(wO8jT_rS0k13lhLsQ70@dp9qZciJ3|c$t=IEsT^vhDnc%S!=zIpmw;Q"
        b"k^IzRU9k$+7qKHfk+p9!m-(<AXXA`FY-kU1i(+Gd!>s~eL3*H7U4(@bAs$^fasw_cRn&8_x*wb&WFHsV&N$X2s@S@CmuW7sd=`d$"
        b"B0q-<0?nrhN~<l@YOGg5^p)d=Np5Q=>&9?ZB%(f1KtqegC0`GH=TA8;72oHGuT<Sp2dcj-UAQZx<si}K$FyN|!lm>6-)f$r*ZMBW"
        b"vFuuipbS$*3S`jvuTjy9`2s2BY;gZ!0WDMH%k*V)_$PDltzSqJt(Qd2<j9b9pXZm!iuEvkJ#;P)xjTkJ5v_I&eF@)KX29-8(w6ld"
        b"Z?hJ1e!06d{z8s>@>}F1iLTO0q*XOFz#xUn@GDsdR!F3WZ~F%Oe=7cICTMksr7%wViqEk@u3l9PsY=fKrtw#Uth%L8r>?A}S>Ryi"
        b"HKBBZ2y6}h%?Qe1E&Uc2Ty_}!eAmi<Bwc&=4fyF~F|F`nr70&;Q=Vay4~!<5te6TijBsRuUcdPVNV`&OogFxelaiNDC>uQ}GYMp~"
        b"vDu$yZM_*)eG!&hJ)sTZhQE?r%-jBQiUOv?^Gh5Fy*UpqIUEpA#^FOlRa&%QO~;=teTzHzueSkf8SoPNa17xI(gn#SgFDC%tU?mD"
        b"nCYz`y?hbokLU`{*xWz_agELaiV!$`S(nGIkspe6k*Qq}r`!q7r$kYBD)0vV>_mF{>7vcAvYWiIllkD$EGHTa_L|xEf7{Mw0uIpW"
        b"r0%6EyR&Ml=G0>_L%#>Z)aVvOkQ6@LHeoC_>dQw|wb}_!PdW-u@$uIz@=`(5cymQ!!!>$QW3&s>;~A{Hje}QTQbMjU%o}@{kAw;o"
        b"wC+*eZS%)~5w^T42H4Vgvr(Ujh@YM?Z~5l>BpiO{meq$rkQv={dVVZ7b2ZsMnYQHR&q{UDiFVralf>T*S&Ij47~UsdY#0w%V+Zk|"
        b"2KSf&%;Jq@k9EESbP`c4hiJSa<an^7!VU%mz~$WfXxDau1@h#pCnjl(W0rxhL6Q|k*&dO#es6p=!g<0Lzh2d(C7H|@=B*$6d)Ie%"
        b"Km$qG@ONbjJXSz~8efPH0{<+~Kgx|<<Nq_PAu#*h(Jg_9srwgBVUBg5=AF(;nhw)z6s0D{p3BM2V*o_VFIcOuRI|s#N3Z8EnGqV}"
        b"B*5S|aFs_-4e+(Jpc3LOykoD~#hMkBfbTg1l0()62!KU*w6XJyDU_TS(T~6fUctqo$!#_|{4-xME232EZTCC-+f?h*q{!EC{Tccm"
        b"@`}KaanTPIB@IFPgwsRj2{Gbd83n#|6Ja`{hH}g6_LzuxUmMVqmXS|8cPfe({qb(?{%T_d?}B@W(B8BxW$LGPt=`V$nc?dmuVagE"
        b"D8x0jhhtkmW@5LbSz+yc**`9#VBz848QAB={e{`s_^j2&V7gp4a0p!w+sg2dCwJy}YSij+p3hxh-(U-6{0)-m_)<OqmH%<gD*^hR"
        b"6;ckL%KR5|rvdM1Lgt$0%1fUwE2PzpzCk$tZ^u{o;;;Q#?!XHtR#+D+u@|7smG-amAGklElOm`Vfd7pgGf2$zoK$r*1_XfRh&`F+"
        b"psy!jgA)BU1bkP&z@v)oBYpZrPif=+9Kd~z$IRpe^+h$u2E$;fXm2^HvxhyyOy+$#8uP&PaW#!BiYyDRydGbYkzsL&VL|NjW%v74"
        b"a$hU;vqWH~peaR_^X-eGJDDzIOCiBM=VU!{ezAg{Ipnb#)6D`wQEZqy<fYU@&lY-GMOj_e@D7K*u>mTYaD`>`k>yhXT=>G)BDOME"
        b"<-LHty~M*p0X)52|LsYM+l-_g!9+4SfqX8dk;c)#mo-iXaRrC-cqK`ww>lSLWbB@^)Hd7S1J`TSyO;@veWVdzO^S>pQes3VM2u07"
        b"IxjlII*k=+XX(*b=u^MQNrCso{vbhIh3q?#u7~%nzMW^J93Pt4hf^j9p8-`*uIMJ{*ZPQVmp-qm3CI@pfevBI$n8Oy&W*p<WB);0"
        b"Seba@TB@1rZH>*s&?Q-B5&%9!i4M65L?J<tg>AxS&Pld@LFrnoe)L1JDGJ1Tpb)>Z#k)ZFm0Ia+k6H5b;J6S=*InOzpro_Pzo?Y{"
        b"WgagXwdJq&Eyu-3xmKn&eyENqvsVrPYgnuU(oYn8fH}fBOIY0AyBYQ)4D<>bwRNPG?}qys(T;54oTA1DLRYuat$skHn<7`B%pL7r"
        b"y-3BX^j^iD3gMt`^2h)EC`KfF2k8`Vy0zWwaS~eWR>!w-Fs+vs^jyI*W;zb8C`|Q&(a0@Icq<gf9>ngKl~4}AjrF}Tk1!uCc2BgJ"
        b"4o=>^9naEb&f1lg1d$$M%gpaXo4sW`)CNE?k@*?QXAgyBzO#BLjL{%=&MJ2m0cy1L3F-d{-i<>na}Q*4lp^2c4}$`om}?nXUS|U@"
        b"qm!pO{>{)Pxo~{4L0v<DBu!iOq|8J0pxVUAQcCFs^{n(@#Velqy5+!L^JOtZ-G_+?6<iGyG~06DeGv>sG9HZ+!aL%8*m2h5Y5eGZ"
        b"3<g^umQEA+CG<gm`Q~NGS|XyU$i|3@pfm$)`=)8=QVm^}4A%q3HKk;MmS*rfz1y4Npkj$^KNJxTFQ(!uf`@}+zy!EhE15D#Pc4{4"
        b"Yu8yVv9~{c)-tbC-(@S2t350RfjE15L3PR|)XK$G!s_L`j3IZ3d(|ll$B$+gt6FMp(xR9NJ4v=!=HXX`G`*dI3Ap^3rt#0_jG`4{"
        b"5mW2ly0@(+Iya-M81rcfcYY;)#ztn~p9~G=Nd$0uCZBac6<8$=cV2_@@H>^j^Je5M(wZ2|W|X2j<yMVC3}QM=#Y8Jn-zZ-LRjRUi"
        b"r-SS4=F=xV-ngC;L{2MeA(q%t(kfGdTihTuw?xt@)uZE-`qO&8q?#bzKQP)zkH@Yw%`kProF(h~A~V}vAeRK2p=BVjp7IW`EnTM$"
        b"Y_cG;p|VvRX;d*TEXgVtmrdGaVOz{(jLF}C(_~`+auWBmdA4FRZn7W_9w@{ukmoWZ^ReZTr3{=v%jnmlT%r+rnSiT6jBS(KCeJ_1"
        b"4Z{#Tl4Gl6E|vud&k-JEs8X;H@ZoHtez0xqg7AUN(`@+}4b^Ez7Hzf(7e4B&hkxEco7KraVzV(JnBSc@8C@@7em)uQV`Uav56Xx^"
        b"-08|c>;Ob~#-GPc1U@@6uvOmn0csUAKmH%}kfl)7yz=CT=>HQHJbw>tf!krs3bMu%%mZ=TM8ox0D}Z(j|HQjN*m*?IJrTm<fs1dI"
        b"yMKq^jGHV<zBe-U3IB0;w5K_PftpZhoB;dUe$%XxM-o6Ink*aZiYrbE0#9^1T86F%l&Baw{u?HJWepdnU*|UxKhlj*W>Z^A(cg|Z"
        b"l}UhzSR~(~N)iTY)JNT2XqRBn^=Hu1=$9)X6I}h%$_5zcSh>+^Pa-<MlSpoI_rn_MGl(2ux+eyZIeQSti1P5yt&N|e)?`IL?N+d4"
        b"ix20XE`_?$X=rUMA21@35XkUr{d}`X%47B^oNM(=v%tPH%Q#Wam$yeG<^}r`f|v{WsQ&1st!ySHsqxwyiTMZahZC3*f<!ohuNMae"
        b"7viJfRMPOZO=YQYd$@l9i^?6o7PdVUdwmhGt#ay+rUULRS~$F$%0WIoIW0AjPbnQSr<FG0X9`I?lQ`7rk>kucVWqd!=S=~bc(+r`"
        b"I%nLvZq*pR(!=Z>6}wIYx%O2u-YR~TmK#eh`SjgV+}{6Wl$NSW#~@K26&SQ_EOK9?`zb%9av~gTSah}tO~0F;6;n+o?Gk8$tjvDY"
        b"KKd2eW9<55>=Ld=j)|Ba7S`@$yQ##*69eWDFpg>J5IM40g6_%56v5)Uq~*Ak4kE43o@47ka$kCg+#0e34;Q;6_20iYUmF@)9g*Pe"
        b"_~~bct6(vliJ0ypZk4fm!tk7+)1Rmu2A|5rmry^Js_dy6RCe&Hky-4d#G{kEXF&~R-UF#=5A3(7aTyn|`jEzUEGEt0Jhi~`l(Yu}"
        b"nVPD2Vavs)^h{_U@X=8vMmlW}Me0HWJl$ikj^7w$=ilMK<NDDti8vvny*xpTFA>Xq>LI^a%%Hd<NfoySPMN_A5(6tO+2CYEQP1ts"
        b"mPV(7kQR_w#bXU)Ilo!V++I-c7H}E*%8v4#jxqo<`L1%#ZcdEO%j!`MnbE~%vU%SiD_iYrB2xgkoV-VfiF?_|m&jTr?El~YVcNrd"
        b"Jt`{)PPbTFCIO}wsp0aCSMQ%(N#vk)Qv`if+22IdbVis!vpZOW<w+0pnwKgxvid~fXvND;u`@n)z%KCcrsTq`O=_Wmdf|?-){9}}"
        b"VKCa#Okq7eP^M96NBI`_34FkQdXa?i?F$ge^y`UM!+4Z%KfmN~<1Z8r4@rZK_uYaAB<*d9q7=Iroh9gZCu9gNZLwKDr77s2=CR2z"
        b"s@Y(vmK$?VY1<YV<s@^2;h6Zr?Ff?3`ciY^MDEZQ$d=-UC~r3t0ye#gp&F{~brD)chk1ea4s4RiuBcyhPJS6HBf+~vq%1m~v>f)R"
        b"ct*Zw=+j1L3p+yX8&IoHg=95tP09;S*WGvT1#yF-nJyyrAbu10S^Kb=N*e$3u=UVv$iE;?v4JifAUH=G)D3N1p`JUptg;nq52BH>"
        b"&l*C9w%HY4COqCT1Mn<y#M!_U4ylU+6Gom;NbHryf2((wDg~DT21QI{rpT!{M_pekwn_3)#2@I|R&z-gT~*=&xB=;YohzCyiZg3I"
        b"B}jpP*@aC~|K=^CLS7;m4_x)X@OgA>?wNUICTVy*btb6Rut((8cjD^~968cj4z)}Tgkw!F<59|$k0BO8#cSE;a1~S(KCt2+gx9_>"
        b"GqS_b=FtDR+eU_|FPX+%x!TMDT^l0Lc6=frNIiN%loKx$qAIxT&)FVgcd;x$fy@@z6vBP?mC#E@9L!Rn!V`Pa$X_@TntsJi9onHL"
        b"NYIE|y)ir5tuhh2&(y_v))*-*lsh7lw+8C8oZM<_;+~Pl6LQs~{s2vf9};JGKaXh8A*()WM~SQ|-IihYuE9B46>B#WxjZHs>X+@$"
        b"2v<wM_?xdPIZHq+gH+cA?4gcqqgx@Pi~vvR?Q{axu0X&J<f%ZUPe~pSM!6H%7l_?QLkWItfn70|><DZl78=A|6^A(B(QuIzu{3zs"
        b"aZxZ-bvT2<q0VnBV->b$C{E)fOo3fKTlb|0Yl4Dk)moIWC}ogo0~T)f<*R4mnIm{-?$Pwp`J(A%$)p9pLTu!RaiCWT<GqKGh8^cO"
        b"&Vieg-YS5{xH>*3a#miARKj&ZwO48Z@=w>w_?Gr56)Z3QS|CMy3QO;x(sZ7V;%L`PXF@*<F@^aEx(*w_akYQBoZ&%6vHd0l$k_s{"
        b"GC-Q*(H<{db8P1el9)?oV83BBpAo>at1^!3>u_9ibx3i1RJsK3q%-Cn3OCzT>ze*#Oq(t}jFBti2X4ySM)(d_EYT}#@-=lqLx?zO"
        b"kEX5E+r)S!>k`I!ndRRY|6(_d9L9|HU4TtdE3Av=wWf=NJ`7Hjomy-(IQ_xEvUaw-eWvh-(u3-&4enc3((<g>9`^p3Km76OGOlj5"
        b"foqdtD*|{2(IpnS>${^fDH##YyEg!$h4aks<MOJf%HB+#;Hs64`gKJjMXK6TMcVLIK0asOoCMP_fJGK&gG1(&$Y4j#iF3z5X7HZz"
        b"DGjdT0CYXvGryxT!8>cVEG$}C+psj>;>z!;@K67ESUC3lfYm2>sVga15~K6{aL-dL5LeukxU0!J7TMj0Ndta;w5td49edE;r5QaZ"
        b"fnKJC?wzeCii*gnxI3jdQ#wE(aQO7;qKAxvu_{E%0>!7r%(RZT$Ftszp@fq0vMBfX!&O%&5lxLMLzRZs{|vw(`P^LC%Y*~zPo`Q_"
        b"?CcF;FIJHvBHN6<sPk?Y)jE#1PJTf>8H&4=Nzf~laI#lSeY2g+bKX21;n2tSV!I>8hNQ)NYFM2O+~!Eo$FubkeS3ykZq|q0{Nr6+"
        b"u$NBP2)+e_(UGMkhlo@%SI-62r?&vfP*!b#8jdA?gDj~qU70$R!iP?Y*5{5DvjhR+$0F4$OL1TesnbZi;-{h>W#^;C_tB@|a*lbf"
        b"QQtH+kRu!D^)}A237)7&-i96S2#2+zbo;+jb@KmBvFY!5dmmKpqd|aeNGC#rtjf<9nz8C&vag1l;dJnJ<xEN6^ynr-JhH9Q1E~N&"
        b"ys2q}>=mW)!)9sT$hp7e;&k>uMl~uvhg3Fs;T{E8twhng4oyA`h=)h{ZL_}!KdNrfff_;wi~_pr<~U07B=!r`-|q^`tiUB0fgOgg"
        b"dCdFDM~6iD2<@IFf`0%i;@&Id2NeC8sljmkmHEtk^h$GU(LP!1fFE6Fi#LTP)=#1&dvkL?RInY*tc!jS`xqEBCc(;F82w5~>{0hB"
        b"_uanx9eFMa|KADs3%K0M<t>9A&J`g-;lvjjrXRPl?S|U7pk^>SA6qS&mVy^Qn?Fn+^%OsFWY`7$$DvSZvX?y%<jsdsE5#H6D&Vh0"
        b"{k2=DicOw9U4g7p!-IpOLo+L%pdi|a*lr%Yzo3kwF;m7g{Ck<GSR&<+YDFAa9(F5%cxaksLBU`)kjWY#UAyb+@bHdiP(%J-SdP&O"
        b"J`MdL#(gU(%VDyi#zRq7<1j3I#|_CEjj?X{sCRX!9qrpUQ8V{CSk_gHmC-Noo7%6S#P3n6nA(a(mW7Gf)3f|S4JqlI4?qL(&~!z1"
        b"0EiK{6O03wxLNjC_&P1NuYC&?d>T-yVVtoU-m+mlO!_Q!ZDJ3nk|qzOI!`wmN=~P+c(m?re}CmD9hP0IR$fCCIA4gwR$s7`Uy+bj"
        b")6Q|<xSMw02g7k%ih?Y_Im0pi)DLQK>z@zcbPC*m7{S=v^JaS4$;s@+Qk0hk@`Z_LJ<w4(!<uW;rWtBVR_{_RyEHD<hLpT9wSHnP"
        b"NRMxEijKG-idu2Ht>2D^;8k0`xKf%Mo`*{&*T3=w9>$MWJz+?nb{o31d9jMn17<LE3q_KH5T_YDc3c~P+zMPPlS;Ys=WJqdwCzu+"
        b"Av<MuF#ki|?3@~EM@ed)FXVSs+qAt}^Hqu!ZzIti<|GhJLt5k)+txD-@uHIUeueNzs>3Q)N(@8H1mGr2C}yD@*yVdaDr%xODPY%I"
        b")gd_`+#+jO!qA!IG-3<PDCQSI>-QB6n$F34{hzbw^iuDunI4@ok~C6^hqKe7Bv;3YAQ{p%WCFWMHE<cuzcKqra2By3<hKA+;IzY;"
        b"JuhC(N?JE!cJ%x+#oJ;xjiTTJSx9m1E+_bE{L%dDbgDGRLc?yuD`;vr4T)XmVU4pHn(#%s>JD;;2;nT!4_i9Y8E$WRvM*bJVdIB-"
        b"r#;j!tdE_VF0Y-C*&4Ac=m=^@aq%rIzqq$yChg5PIN`3UWW1IKg_gDJy^HU(&wXKA_VzNO34(<YOcwig${b6SG(M~iJx=vM$R{z7"
        b"=t>!C+iE!@Nd|-Va4Sah0Q7uWP@>z&Gv)`|O&W_Wk`RWGT;+{Chhrn7M}t@?X8JMj<{bM%XP)}$PMmi~-Ms)XMX~QUa*?5gTN1bl"
        b"mis>Kom=9kzZ|)4iG6BogrYn>?;>5T8ByWCM7Yfk0V5~Z^(p)5k(xy!Ib{;20q!}jGwGE_-CA4bMi*J&O<>LyplJ>3Y51$1IGfaW"
        b"{tG6U0mtf01-eKh_qE?{y=^Z7e&?O(I>UjPeMhfxg%p%x!AwCK1PUR@atB*8Ml;~cpm+`hL$9jDx=yaj=Ptq1Vh~LRuub<CON8yx"
        b"w6O2J*raG}kYX5eTbokzeTXV6vU{Gtlj?^)nUm`E{y7`+0>xc?huG<{BDv@7SatrhhF7hm9I?&wURX=uDTA=;Mgfus)+opYuY=?3"
        b"U%{*U?|lcZz<xFlCj-MzRWSQ08cJNW$GNdoW}tm&SFSKbix_fS;r23Q$us7^tl4`I0CoT&62T5sW=Cr<f=s=mlbF)$WX<vKAjHOz"
        b"Bba;5MH^w#G-JL%e$CsBm$x?#TV{XmDpo<kng>nIi_AJ85q{Mdpc$l7JH5;cFg#cVO{g?T(j4{STT-H;niE0Q;LnR4@4`P7gR;Oa"
        b"2kAwt{pTcm)r~lLUiDCMAY1&OkK@dY=c%?keGwg0mwccj=C!VlW9*{rnTu0PCB-l=5jG*=LV}VOw7rY7aH$z3b#EuCD*<oyAPbV%"
        b"$y)sRd4&KD+&D0$Z?cTfv9@K*7#{Eh^Q{IA<IFT}4_JH#c85?qW~vu!ikag-(q9#;F!e-p{KVhIz5JXlGL)l-vBV}Qs7>1+$<K5}"
        b"(O;gRb>nvg553oUHh#~mu(nMVE*m#UD#-0SBD$-&yWPQH;(|7EIk+}WSn<r#!bof|WT$eBHPqDB0N9>86H|ouqYKY$>v_~sV`Ab`"
        b"71A^r>j<lWo>PcUyaw3r&iMAWR|*SjFlg7IcS028Cwhm(zxPK7<;n+g$XGeQ-fJjv&Xq&LGCyQ(EfOkjBcp!N{RqOJR5*X_a~E0%"
        b"4_eV<Wy+~W-_|Use%OiQa(=DdOyi+|KLCqlWa`N#rLe?+gj928;jChWIe5=_UM`Eh$r%iAsmRQVjmnfjc#K$CMh+X?uuVn8IuPFa"
        b"lWk@QUPKNoIt`Vz&A@NMJw5@DZNcYubUQ)d0Pv99hN`R-r{hZ97a7Kn#&IwYEoJ1+KBmq0J8c!uQ7A)xk%BYS^&SXGc*k?>ULvCm"
        b"tqFy9{fzzgUwp0>4xt6cKAMZ?K_@SZDt1hQ;{XJ>qtF1pjO6J*EYIwJ-Qw%?j{Ggcm}WjfCz+C;)B}v;@(}UA1E8neCkomw;?KIZ"
        b"R4do}90le9^bL94E{NXup65L{3yX>P*5lMp8RmP@b;kNY69iF8(DmVK!yOYfjNI3hKSAV7X1;@c9{Z(RnN!Vuj0jwIAu{b!0nH@d"
        b"LfJmYA7)7zo~k?ZsS+JrQ${Vu#LYQrs27;B_GIAZvKRQ94Z>vcx7)-Ny~0iEx1}Pj6^!s5J&z#a-$^i*OWS`@B@TNBx}AkCHn}^{"
        b"9_DkIf(1B3ciok)e8f8-lkcy(S5MQ;oe|3bcr!>S)FZ|uCF!!xrbio+EXl4QXP5`M6bxX3GZ`1W*@I_@#hlq)I$Tv4e^mf{K*JG#"
        b"WMo1o`WnlKPjdHblFd!r>1B&pH6>oBKP+xcPvl~6Y{jHda(W6azg}fv^o+ehBMxXShLQqASdz=&s{?9+{L2g>6Bz5UPZnus!>^bu"
        b"+{lsrguSuntn~yxkHy8BH~jk{LT-P3kM{y#Y~7jIKK7g^JHnN`TAsE#9UB2Aznl7g3dzE4g2#d0cV+`s7fmlEhJK*`CM;uofYrrB"
        b"+)WDo$E=E<Sb7_`2leO_Ou$B{Zypn=(0n~?t<jarqqa^$P;t>^-?3-H`?X;FH8o9Ny~G8m!e3$g&qJB&AJ0~wJF?TD1UmRoOga;b"
        b"Edmv$F<sng`miO&B}`?PwrgjPXrbe18g>X-So*iree#Ks#~w31goFG-&K-*RMd`U^#O?ygq&uT+iePn+%pL-mf4TmJr{7IQ4bvxH"
        b"{80;e;OddsBB%dmzKV|>7+c9TRUa&kIs9$<mxuNOe4i4;2tS$AP90F9KTTAoyq6m)#Uc@{K$lb#Q?U8FxI|ZVNSLY487^w@krogN"
        b"zhc9F!_H8CnuOi|_z}dzg%lP7b9RcnP6I+z0M+p7D<U!el@LFE{7I66z5fnkP(&x<xle;#q!;C#|1dKjRi5l=B`H647Hw`FMmW-6"
        b"!j^?NLVQLH)b%vRidxtupP{uyCe|uLLAT?rbR!V$sy!wQIpAPM?9B#RaRA}3nsvXHJ4f7ae23^8Aqwy~pLH!;6ID{&M@>qbhs--I"
        b"qWO%QZ?%D-D)f+SDdYs(NhHGYZ9eTS;7a2N4*lW;T^oqvuHnOnX8*gS7P0)Ja?I>ziE8KG10Gh2U6a|JPOA!sb56ajnd6YqmzvtZ"
        b"x)r_IB%C{>uo#${Y$fXqIb3QUfC}`+oi5J_%vxIxZl0cBeL{?1JWR@%L?D?X>Goms{l%W4O78HZ&GBf@moB%iYqq7ZUKrWc@_v92"
        b"ef|=<jc+F_XvAw{)#t$o8jd;2<Tx2nVA0`g)r}aZE1PT5$hXj|hqw%$Lt`Zf&c61NON|!Glc(Q+_Bb^c@O)si=Gq}^SGd2K!YmRH"
        b")#^_D8U)!@5#ASjcq<gyNN@h{*Mbq<$RGoRWPgN6P2r2E933t`4Yo3`<ngHYVW$XQBN5P&9n!MiVLTm;-j+g%-)ZLgWd4s|=#<QQ"
        b"7UB9S&OcbP4F#L>>~=aIbI<w(K3rQXL{Yxzo6%sZ&Zvu#I{7}pL{Q+G^gv&d-HOW|OZ)qLf=nBRsX_Rqv9syR5`J1UB1uNN<JuO4"
        b"_j@8M7Wr%e_TD@}_h-?YvY?|EFcx|&;pfr?YH>YFRs8m6iXuH-o@8Y7@i3&;0I&-kgxN?ynr(Lq=Li7~<NY3`wd!um*K~(c6h6f+"
        b"E?B(r(^gLEO{DR;#`b9evmzIXZxF_74fCn;kR)Jgx`qLHFFhMMw6Qwb1x@T+bZc|MR~GNvKwHj4oPnoJ+&dNZR&Y`N(l5u>^Y?2f"
        b"QzHI!?_-3ReO~RI{y5w2mZQqlkvI~5Hji1xby4S<E87l3nI)88)?bstcYoQ{D!D3i)<jgw!-Ofw5YQdK+wL%xS5e}kIfyYYgc$|2"
        b"N2yow>p7c>{&524;0`!%)|hj?<AL>6Xc_hvEDmUZ*oWwI!z=h{Cd+~rT1Ze=t@;imt<RX4f^-l8m@s<pl~18x3ztqK^oo}lH)u~s"
        b"yF8=sQ72Vy1wj$`sGWwTA=V<gdqYS{7;tncsOmJyWsVvN6OFW#UVyc5@9%p-obtz!<lmSsz`U=;T&=Ul*h7jijOLXN4X$ENR^U7s"
        b"QJrw3o<8G~isjwGS|t4dMFx83N#6`nZV)jvC*b)%<XBe!c%nDX2F(Nyijxh<4nEYWd+iyjK>ne9L3FQmeI;0;x5hwKbm?FRe8~+i"
        b"Qn8Kjnf*H+`s3ySG{qoWV_@YNG_}v(edC4lRNOHCh~#&&w(X|hZUtA@@G{<{!*dC_#8k}6Bs>-NsK>(V>Z|bsFGILW!O7!Y-h?PA"
        b"6*jRiR8TpABNq#aYI=L^ZycWwXR1@3p`n8x{<+82vlXlR#jX1YH_3rh5xoJdJ)5pz`4A=HaS#v77`&GX5deWD7?q^lV}~+6Pq^Xt"
        b"UgGVKMr$(%q_5{tj7CH-45M6ALX<dNchx&8kVGvL&_TP;oL@}6I#^(WenIu%zmKpxy&Z%&)<tnMbnEZ71>5Jl?Rgf+wGHKFiLwuN"
        b"BG!gkBK~tsZ>d)mmkJ!Hwxfv|$sV9HV}7*sJ03`?$J<2tqA0?dSBbywtAarD<9%M_CncAo7?d+oUwdc1n6(Ji6YL8!Ozf=1uWbz1"
        b"WkVB;0*2vrcX#&&8*GejM(5~mM7kRU6eL8#0231t6$85!6AKHwyU^Ee&-o3{{o#6&Gu}__KUw`*di$BlmGbH89dcIn4{S$p>zSpO"
        b"LaxO8I!?aB3pvsAHX7A?8rBszW$r}E2WLVQ9`C7JK8}qZSeC423*Ik!ig3)}LcN~Rze;%tJI1<`*^vGIv!}i_8Lxq6wFd9c*gfBn"
        b"K@DEqiF)kTMf_5J{?t31_%JkNc?hrfrp;U5yq=`<(|?}5y|R)$ofhZYx9E??D{1uD(+5mi`b~?7cY`j*cY#401DH9#e@&9Ni@&_0"
        b"A1{8@dwY>_Y3MU2{doMXw{fA;b8zO<;4tKp$C@Q!p<;(GJI|A(<+%ADQ)&+EEcx<c{bcC5j3u(Vvxk^oV-nLZbiH7=;g<S2?M(hj"
        b"@!-#Uky6tgZ|8E;1bD#8({A0I;k)-TuiaZs%{VjT@$d%IRLs3s5y#JMxVbM5)pPy$_~wFwL+iY*Y&y8JRtb%Kd82O6`yHs{M2~ff"
        b"r!L>Dxy|CnjP-B(SFXa4CFm{FFwS%lA~T}cyt!sZ%~aH);M9!gjd#{Qu2`!0wPmG8@$Z70sDtr>7t)}T&20ygJnwELQMV@$>`#2x"
        b"C&#-h_t%^`y7_z)V_9k&_pPC9f2#67Nk>hO|AVy=-5U~aPTVG;)q4tFdF(nsyK-PwWucqeh<rtR_=tIA__MVQe`ZCnG`tMD_()~>"
        b"Jm}7evlU1FuGIgg9k+88z56?v$}2f^X*}@T%58vomHX<JBG$htFsgp>&+#64=R1u&{hjZ;(EHP)0|Vt-0XcI8kLM-*+EQBd_H$CM"
        b"rD9nO<K&~@w`a<o8dts??GLU&ufAO(zdBU><ZfRTzRucv<}a4q5-cN1JlnNvLcc$9uw!QCw6E8{NGb_(7Z_yUYx2hAb#tPJMhf55"
        b"EC0)Uzcaz=*|qOM34UKcRj0+ZzVAq`i?Bbr2x;-muB}vZ<;L02hZh)Yit{cXz7(se4ORCsy5IcuThx7XOTw(!f|HL$j|O~-c3n)n"
        b"&?QJI@ZMLtu03a7L0jksOF90jD}cY2X7?L+yJ(X4s}_EU_YK@@laKt=pFMmqA!+Q`fV}eGt5*l#YVT)sbOi8EZrN_^oO(_McN8BD"
        b"4X_J0fB2Bok}5FGBu0^HliZ&97F|7fqTA!`)UBF}elNL<!K5pXTF$Hh@Ay|Xcr4~ZHq^AidP?l_wR&SO5qr9JX}B{W?*8R&btHN1"
        b"lc`m8hlRP&ktWa>==IJs;;Gi#Hw11ff=#ra-)(<#vqMF^cYm0s1aB%i{R^<k>fE(1-2%(ehxf>xpp^?>Xg5RVKg>#cw{+xL(baly"
        b"pRk_4H1xsG_0>Bz0DB}~N;jT-JgmDW9R{3Gd|UQa@@1Dt>GIvTZK7L}XXTz9BCYBEuwfHkBCxsrdB_|)tAAPeV8wdH&HZNsrxol2"
        b"&Bq*i-uvy%3V2)F2}!?@Gw*kg_)^BXwWBME{d?6_a}<iXe~4+#QqVuu!?+dAztvBwHXJ?ScVZX%@=n(^dzbVb72%7Qm$W@te5c9}"
        b"9kFL$!b?NojfW&)%IH_WBIlv4Sih130N37aa?)Xp=llCtkA&`aab9v=aOu|k{mbr`4&i?!9{w8M`NJWr{4O<o(Iz=+{9b2n>g`{@"
        b"X;qvvRvQ)IA6t_?m})cot3`hB{l<n@>4QVhi~Ck;rw7L3PK<P|9Gl=@*tLO~I`Y0TEI>Km{W=;p^7A!r_H^IZgurzzPTS_^Chhv}"
        b"RMx-sMDyW82?%c3Ge<$t5sTT}$|Yy?`|b>U^yp^)Cf-D4F91XYBsbpB)ZGcU+3^*Te;=Q+`|;P4v59$~jMqzFgq-}aIX_{>`zcV+"
        b"ev@+l{JJ6V?CzK8MV}wqY_>o+aIecTf3hsrQ#Zvd0uDVH+5kx_T#!2RP{QG?(0xbf-{wA;?e#A?u*kGYQ*&=@<lmp=&Rz{<gB2tH"
        b"5nT<c0b_hwRw3v$$xklVyR+@r(`f}ByNgi`j{f((7ak4Tup;+HAbSV2u5a6t9$#=fDCu?F1NB^q<kHW@WBhntK|-1JzYh5EU9;S-"
        b"b!vc6y77GI(AfG*Y0rc9J0Dpcv2dHku%ucj3n-qPap%DeI;-(gUkLw5m^R|wfIKVC#=R>S_q$-S*uRK2k^uMWOR=i9p1v<cg9^6*"
        b"Gb^Q$_s+ee`Gqd{?;(J`dmhrnL0Y253J*?c+N_rbV{tu6*FA6((}=v?q}`&?slEl%zbxD~dQh?mZPz1vSr4kWM{GE;``ibsS4UA#"
        b"Sb5eDmIu2HKq?Buaz1S^`~Nt(<Z||3Y4C{rRVK%w8>l;Rsw;k3DEO`Z{wHX%e9?||0|}nT3<vw?I!Y(SDf>pIZ>Bz8Qeb!7u(Or7"
        b"XirO*FmY;P?3iyx2ElpNpANC-<VA6M{pzgoAGC%F%lfbDEum}urv~a44!lq-qZh8r{)lv3zK7nohOMKs4sJUd{qD@erUX0bx?t}`"
        b"<*)M+-rRiPi8v%XSP$Q~@SL);B#$Yayg3o}r_g6@<#!vLXK2S{*7QQm<m)54;v0sq35%amZ!I_OE~|NCVhqi>0sG=WUG!qPuGt*)"
        b"6Mqukaq`sfcc1Ipf9!4!D=*s!z816RI<`A(!$ITe8=}P0@kg5~naqHex6eX$&e`%ICq5FGRdj(1=AVs>nEzgBVEk<gWNQjHe!79*"
        b"5A2&QeGpv*yZp&QB|b2=Q)+71aqEyN$_!-3en80~jQ@nWMz=phpgTQIcfg_jgntZdg!6O^U~#xHqOzuM5ct4u<7yN5=a;ibRD_eA"
        b"O%FmazTvdEFR-@UqbZo8-b?C<v%F1f<Z;D5S^FF&5+22U58doaJod9<-`qCx+27CJ<2UxR`Yn&vZ!9{w?p)<<pUP%-OAzo%;v<Jq"
        b"`@?(3f)8N7tR^Mw+rO)D^{N7FvhB{m8xt+U$2^Dh?$(1yMAlpMPxCgK+uu6hbB9YV9$CEa#G%VqPLEesAM<@ZwBua3IkDO4xLcBi"
        b"k+`Oi`}jP6a=T4ao23|Q*XP!?%;ils(B8vxe5w7GwG*=Em;YS4V7p!R<H>QiZu{IlL+-ol8#4zsM2<FZoN_q!_|lZMsxD4!iyiD+"
        b"vgB$scJ9aKVr|g6#ODDIihhT{^G)HU@orNv>$|%i?0+a3XT7(vyL)+eWPxHu=)<k~dupF;cR!+wo%|KOk`CB3e{mRQyT`+gexx^h"
        b"s>bJ^{24f>`+Muc{feo>tNKTw?a|jupD<Rt9^cv3KjCLttDFDhIfNQt|98o*C2clyjQC&fHXGZgwVtY%1n!cbb2Oz{@8I%~ux(UC"
        b"ePzkfJO%y3D&3udTjDL=fepdE45}yOq2FKf!2Z@9j~1bhx+G1$zY!XKf7`SB4}v3{v)g9XeUIR!n;d`O&}6`=v`2*<+g(#l=Mebq"
        b"yKY48iRegr#d&n2&Ed<!RX@G2*Pq(D6FT2SNnGwS_&hJyFZJ=wzC0%r<YK~+*GUmhEfXbN4U_cd@eB7kZPoB`b(N$0x1x8Svdnv;"
        b";?9=HJPa46CVF%wx16iLOnd$gSEe-9KHGh`AYj*q;jgSC?7@)ur3wD87|LZBv9f*V_R7Uy+9EH#kM{Z=y<CtdOt>&hS*qVew6Ith"
        b"_pZq5UxWkMqh2VMZLI%$`No^>d!P3oi0t|jz~8lC#pZ6hw~Iwxm38fz^$o3~!mS_dM;%V8OeH_cE}u-fD4YKL%)+l~WEF3d7FIeg"
        b"NIuzWaCcp>788lz9#*w(=z!91k)5Ic`O)j8!q?}VUyP^eRdexcv-`gz4pbx@Sa3y^wW{khD&*uP(Ywt;pYo2tWv*?p&ntmnzn9<G"
        b"RyymI0G4~BZRf{l$kWe0u~uAs8ofENQ4w)#+^gqZ-^sY2La4m)^UvtU-oUP)blCXBw`L(=$%XRx@gwijC$v+*g{uT7cZUz3sBPGC"
        b"_qep7=iAOnP0s%BpEo`kx&@fR-}laleOtfkAEhJk+v^SF%%?BVmtE#0)nDfx<R2tF^&fb3_ZOOuj@o<T!ErLncjZgZksQ45N+HuE"
        b"?Y-N&`^!wX&JW7tWtm6qPv=*y`o$hoFP--wwyx~Qyz!JX3+>ugK2psGo!<vKawu}5qPP3YhiL8^?G6g+k3Zc0YgZ=w;0_J!qwdxA"
        b"Y#&^&_HJ6@OY-}PQ-WBZvsI#(sG|{UxR71`&?Cbp*ol@~P02BvR?dqm@jxYaTb~`2d~49k^StH*|N1`}L=7%Lq;s42tu@7`t_D^K"
        b"qj!_;xavRmu8==G^}u+f9iUu)Ykc>kMY+=#{D6t=H$ea74_aJdmaqF){PncrCw!LQt1L<LzwBQyd+5gT@Q|4v{QE|~-f`-uBHO8>"
        b"@5^fzjJ<m35FcL^U-`-|4*2z&+eEt}h;iq9$CL7Cr*N(At1sa5-iiI?Z|<b*czu1v{1bLsP=;b-q2YCX&4C-qgTI;Rf2)=(_rsn_"
        b"`pZ2vX+CpadPi_=_x|=vV<kc7h#!+IZp(_3zupMT7g>xmA#>JKJ1#*g^RLX;npf-a?urcyPaHyZ0#}`T`X==(ZPgdYJ9yzKtLTz{"
        b"bGg5>JI=&Bdr$u9=8bA^d~AE;UB312zef{;#NLPPrDrE^TItSSd(gM0G5#+~E$uCYkLmtM-@gg?bPcKVzPsr_EXQ}@ua>8WudeGX"
        b"?wLyT%){1Cs7_41{pPy$%GjevlS`?TPr)UGu5??_uG(d+rp<NFS3f*tw`tpo=2~?l>+k(dwIBN&2U48lWv=)HfSu99`9E0byTL!N"
        b"CO*$_xslT5b;xUE-P%isYrJ*reTmt)1uZq#R}EPrw;9%b`f=Y!98z(+hq5_t#ha`3?-sn_tg^FA?MZz2Q)-&tKD_W*W{P;j8HYUt"
        b">Uizd*?(7}LcgiL-dufqq+@$8;<VzQ%XOP-0%-rt|C&_T6X}V64)pMVP8HvFeAKIZG<DZ^++G^$P<SqJ>zkg1i-+E0HyzpZzIkbb"
        b"IQG$0T;F%v&40!P%BKZ{jE;K0ps;&KPsTDHpIvY&iQj+5VR@kWlk4%1v2!13y$clM_$$Gu-bT%;xTI&hXhXHf%AQrPC^pRxn!hQ)"
        b"^QP%%Nx?<TnaK!;-pZ5c3odU_zHrp&`jh*HDtHAarZcJ@$#x7Y((e6uH#*#~Z3L7mu@NNRz#}gF3zYR6u6eiPr#!mvUY}dzSk!TB"
        b"6@|MZ{Us=9GI0I$9p+N-@Rvu+E_p5bC;h&|@+-{s!-l}~h=kw6rOVRF{$|Xqw#kU!R<dvTqVjgmftd13$)f9d2g6M2^L?MIH#`WM"
        b"brKL&`ReP3^VG!gWnM!c4Mjsl_pj4szOy!W+#Bux?=IqGZNYN~Ma1Xp&Xw)!hfEK)HP4{xF^hY@F0vRBtZ8b3T4v@?g%d}g)Lbe9"
        b"WndcX&%WXVkGY&E#YQjP8+QGC(wT`#uZ>4Wa#lm<&F;nD#7;Jh<-0zo9kkp0ui-~O@n#`=?b;oT0{g>fZTFgtEf-Jv%D&IuyP}c$"
        b"dg+>|sT+gc{SW4Pzx%HEs&sn?Jo1A4?=L`5-;$QMt{y&f;Vs@{9JDsiqOt4r(sgi`nWnq>Q)Y$JlcqZdejn+M$SJkx^71lf&dTN`"
        b"<PncPpI4jVItqL;e_@7U&EySeQfrEO=M8nqpC4C^?c6`pLGQ{cZY9>QJbvWsBA+`y*4<q5_V$0JUXG}dTN~&8IZHX;ex@ME>gl@H"
        b"fXhD38@^Yz3r2=#=XBRWm5pu<i394E&!gg%rK|3}I#k}Ohc<ur_jIXgv^4L(8{tsA{(Q0VHsICHL1oKbYMetXqUh!o=k@g!DdVm0"
        b"pQp66q(83QQWm~0=-c7z+pR92zp`l8KGHtk^7|XLVMRm9tEGh6sRtDi2}#?B-xNeW*g3oYbu(f~*Autpmw$p>sMlxj+V$_kSC6!h"
        b"8*F@FceU4j2iAE#T&1m$CQVO5&s&Z!cbYB_=<J+VZyi1G^Bdjv<_ZYAZBBi)NFIObJc3j$Nz|WKSiY=J9KSN(!8LAbZ;sE?M<2Va"
        b";b(&)4<Sy2UW*;Gr^>O#%Vs-lJM#?mbg7?qE!g>ba>DJFB!`zRzZCM-H64Y-m(AA`E^c~JQ{_Sl1dje>&EcJ!PKJ*j-%tX7896Wb"
        b"W3v-yXt3m9dCAF<mPNh)v6{+{^ZNg6{Sm;I=bV1Ai1FI?%6ZpC<K3{#wwhnps-b(oaW^OA-|yRJTN=)p)`c9b-##65zNU-2ch`<S"
        b"UDCs>+{Y_Vyj%6d+BX-$sXO&{aO7Iglf;<3&)0V*rViImL^wjq7hWg_`4u8Rg8&hCo?gckZt}EW)^td9XjgoO<?lQO-!Gw11b3Kh"
        b"DHz?*x#T}_H@s@YiPLiz{kHVPcZ1^j?C<jrgxf9HkJ-93Ee`^m$kyW;UWm4Pu~whHb@N&q@G5SvDY{QS+v>}B@j0*UH&qtXy!97p"
        b"?z3)L$6!z9Vvm^H{8G8ot5Oeti>>+vrx~b}t3&4p^c$-Fr0jmSS+MODe9_aYM<-{_2%-LXbgx>0Y%E#d_Q=ApA+#}TLCW0vK=PFf"
        b"XA{;8GuOWU(x;o_0a9QVERXm^PX+E7a}Sc#imX+tK<12Jc(4Q8>lPp(C&<&f1}Z^JP9JIVt;Fn397D8T+xg*wgFB%m;qzJ~`7kdm"
        b"!QB!$Iht|TQg2%E$7R5}@ALOP7TRMf#NxugHnoYv|3WV=V$F8j^xaTD<u(X>GAFU+={%`H9C<Y>1GjA{>r-O8KcIfw+wD*ObR2`e"
        b"0)ctJJDXZAd`vCH4I1BYohRmQp7&+?+|cGHVHtam`Sn%*e5kC>U+>A^)E#iBeB!*_udl(8&UQzl7k;VCZmxXCh}%@&g4(w9X^q|I"
        b"3$N#>f^%uk7zn3Uw2idO^4#;D2j#!+*A>Q;K^=luT<kNhz4J?8Jynq3sW1Aq61w^tN8QrG1w0?9Z5rI&67`%2t)&!R8+p^cSt>He"
        b"d(>>4+l;tz`Eu(jm-ujl%w_2!YsqQ|HaDN7zAq%+i>1*UM|(PKigPzFUR^6xjyq_|EWIvnF%|rEUYMn32%hf0-Ty0V#-~d|<BKH%"
        b"!{yk67up+Ib{{#n_bPi=tL^@4eyP?y6K<NlRL6rT&)OamYsm~Jrvvv-{20!GjFy%Ki)#drHpA)p_pD+=4%XZqxe?jDrA~K&o&Ccn"
        b"y|k=*3-FGnX4M;Y$|F;9%Rtd+?7_DipS{AYK>j&xYva+9!a6)$b8ZTu%b4l?`Dvk7(w?a6AshMUwzRxlY`6B=lhs?>iKrLFk1uy&"
        b"Q-3p$aJBzcyovrerRB|eeBoD*$7AfXACY?y7nd+rJDw)rmAsWXUGFVCkb`vl0&;WT!#=scw#mwl(&2j~>c#b*!^)&J2karutB%wd"
        b"<Sv7EC#R0T$hlj<d63)&M<<=Id%rSe*7vGMGmu;U`yLUIyolbm{eaiTf}-c<)14QPCHLNY2Isj;2k4d<9Ni-pu!!rX1UuV1opCjH"
        b"hp67#rRdY<GT0mR6Cv9MRwM^5#2KpbQy;V^r4~UkF4H7DbWpR{(#q$h$90Tdg4@F)7Eb^!V(3JRA<niQA{kC?DK<EJ80seDoVqI6"
        b"{GS>FE_wgawX^qy2nTL?NKZO(*6ju;A86Iu`HZCC$m~Jp0-ZIFQUf92@h(VD3t`e6*A&?dhf_^9^9=85iypTy5!<j~D`HI!U`X%I"
        b">pHr?=)OQ$h}@s+v(BlbK>|L$BMz$tufp-u+#ss-l+Z-7jgxPBPSQ~K-#??#*1);dh)ugb%pkkb&~k%t)P*bBIq(Vq$cnSKW~t0v"
        b"zKudJ>LfSEH(o`#h>rOv{9TQE?5&E2b<jKfW71Cir+tAT>@jKumUL<Eva1bwc_-j$eahGp?UMO3Z2);)W%;w=skLN~!wi-;;e>Fp"
        b"P9SoB_y%1cn0s=}J0<mBu|UM;vntB5v|0Nv;jMQWLL2tPb}bo1V%}~8S<DPh--N-DGW~@CX%v74<j+tdL56=v*I!RupJN^4Z#ms8"
        b"ahIbqq4Z_(Nri&-%C!E2KaR_DPi4SItu6hACbKNMl@wN(wVT#$=1f;907avLe}|#&CBmAIYGYN&L6J2<etRAG>N*`$l6NifztUsf"
        b"w8R-c8p-h1t!kwkIy~i)eKSe|mK>iI53@nDfl7ip>n{7X-Ic@7U(5nD<AwY<?}{~n<rbWbQ`UH{axy}oU9shaDxph8!Uk58sNSNA"
        b">bR;5sAdZw2`44c7z#BCsm1L^i_pS(%klnAW19Av5K<HmmTl5G1+Gtb_y)2ui)|tLb%(<mQhA*>Cf3Z@u-%50YhjHJMMg8hJ%RgP"
        b"ED#0ctq2y!ch9<dn&PbXD-IeZ=H^9UMbB<fJ5VCs!GSzKel^j%x3X2Ok(!pprzI22j+BZ}YcO(Iyfl4XtUBLHfX)p%Z1WtIYcdrs"
        b"1GTN*+SR<1MS?*pol)K<l@&&S1UBni_~=j+SdF10fiNI&2AZ_vLQZ{aPYB>f>pchkLfNa0vip_FH*dS8kKP}w(4x6k03QcMDB5%8"
        b"q8*`feSo*)4LFw#&?3{2Qg)1$j<~onWmf4thfomnF$rXOfVm9d=nqM^Ams&|<raKKI4aTw4OkDt3OjwgJH&f=3p5$vYnNsXWMf#Z"
        b"2$EbHCgpnB1815OS&bxZxa;Gs3BLl_#+C9UA*d7+K7(TtS*q<>DNb-$L;%&o&xTN0AK_me#KGqffGi`Mexb5Ha%B}5Vu1&WILnSv"
        b"qExYF)hvbDdWnu*5e_1pkr*?0L2yKTTu6xA-W=tOr#3iNr?q)9VNwkfhNWdtwqxuywqh*?4CZL;Dc|P2PT%X$rKih4Nb|4r{%`_M"
        b"2F#>59c9}nR31zQoe2k{bsz@{D=LUh>4sT5&U?-hLwTMsBFle9LPXRF4+K(<2uYC{^`QW*8{=Y0mMpelFG>Sb+QUg089)REsbL5_"
        b"L`N0kFm#d~fgV7$W)?C)GM-f;+n?v10yjSiLXc9+f?7}p7}kS|1+(Sl0igv}Ks!$xHckdaiMir%P>7KNa-$|du~@$%p~gWBhH?qO"
        b"K&FVr8Jw@Qvdx$$O_)6&%~wc4JSZ&{?xF%)fbE!IA_!s6X7hlCKo>F+ra&-28IdV?G#w+Aab{^PXx=4k=TR3GiKC`lYiV>00EA=U"
        b"0S4z8kpu$AM8<o$f~6>qHkgmZFa;TjA=Hz0v7rEv0<!CP&&tztd94hjGS}lw-E=Yr9w?SEo%R4jlxPJ)M;|26v^=Xfk#svRmlYd5"
        b"+a~fW1j}#ycs{vpxtK^ebpQ;mP2M8-*j^s<yd>$EkE3s(aG56zgQ9uz7&JZ);b*nL))Hd(yG@ebmTyPVJbrt(y0m6-?9+(V2IdxI"
        b"BzUKXLk*A^p6}*e2uupxqs^?}@5*;!hRCjzchxm7Simeh!zxJ2Xm@I`2qbd7{BQfLdo)&%=8+lHbAJ`H(-#4>4Gh9C8Dwgh{f4hj"
        b"(}lY{{n9Fr3nF}$H?6wL$paN+QnN<3rgkJDRK!R{sAgBf>L3z|7~*V<=D^M7tr!V)M@da}Qy#qdd0+D4eroIvFG#6>jP;yl1ax!U"
        b"jIJ(}b9YKZcpcdW>|;TOi+J6Rb*>kReRmvaYbJf(cGZ<Ge&L}rW%5Qmi)rUhQe3@NF?0F1w)~EQL=d4MNiEBA#M1}wy1rC4@AM15"
        b"D{Ji_56$|ru<b@&I@B?vAqzZWNL!+pgR7ita*?84s&tlR&p^1i{%`k!A~&pqIRxHO5>*@FptPC;VQV~cKy&)te1n6%cUj<TqN5$7"
        b"!!x)K`2_<Xsh!S)*Jd9JiK#}0J3|o%0g<wlHCFL>HDyi-3IL!8wG3M=ln6nJTzQ}T7nDK~suK^mt8G`yqhIC~$=L0H^p_fcJ#R6R"
        b"5j&Tx0P^DO(Odw^uPkuvKOTf`d;i~q93wTq8y`R;{`JlM$Pah7a}y}Q0ZcUx;V5FK!K6Ug_75}vt>t|AliQ+ws8MbZwiovhVMr~{"
        b"%^5J?&852_j7ekj1o8DycaF*ic=gxPa_c`%&AuO=&lges9yQtw*}2bHtG6fFStGM;(Fz-#+}9H`)ZD+gHnai5X)_N1f@!C34G61@"
        b"7BOXhC?95Z305tDaFKW*2oA-|V6AM5YD<`6Vw^ci!JKgjxfm58JH|`wCtC#=d{41TTol=I4IhfOKW!7Q2#P*g?70^C-`ZWJmyK()"
        b"&r7J)oF?N^f>$shkk;;3VJQ<@+?dmIDqg3=rE{7}8^fa?eDM;`TbA$Y0n=0DDcbOI-b@lAFu-#v-^R8g+BH6A8EQn`tKGraom#DZ"
        b"m;M=mCQ)e!ElEVD!4yE6mV@rGGPxgG9nn~XQ8_QyNdmIJzi_bt)^tbbJzJ;%W})0a_*E5alN%6{w@>zG<OK8Nnlgud_f)(S#<V(G"
        b"(54EWL=9<j#$X+MVegKEW>SLCwf?i}ayCTmY@BbhBw|T6-W<J5)wFz}jhuvj#N$ZwQ)aq*Up3{%li6!$X=9xv?G_N79BrfHu8;;+"
        b"C%LLBLX7Ka_S*!WA*>lvzMki05uC{Nq+0-7XM-F_J0$8Q+%ddn@)A}DjAgm{+j|#TLmcdcLCniQK;JMshKukK5qpghu`{nQoT;Hn"
        b"_KC@kpa?fXg+qc$&zudz>J30|U>rt7l~G5}4rF>@wS=WXGh$6M5TKD{0ZlRpPa#+Jy8`Lf2oJdz&6m*4HUv0`GLz<;I`bp}IPj7g"
        b"+al5Ycu`uMuPb4*2jI?V>`N7nA#aU=Vn!G!g9(GA!2xz73#+oEMrTY8K}20V<Y*t}7=gA&NkPI>w!v*ib_3P@KwCy2b)f*qfgy>G"
        b"R$^K526xgNqed62D#vAp(>ZXuKn-Fm+{PiESbJ_;J&vFdI*Y(y7af!a5e4`eun|B2vKP{s06`Rp6n;_=$_w|GZ>xgoP(h`M3<*mI"
        b"wG@$&A?!OzSXd!3!6UAaVsepbFfgke8v@H35KBkX!(<$~71kC3a;Mul!{}*yGnUeF4jX2zvkRcB{TT$QGZ0LIl3escF2vE7;N%ZO"
        b"0VpPH6c&rru|#3WM3PqN3ZQ^cBsGB+XJbL+nS4zEA|T2sn^z|Hv}cMPpb8Fw=449^$dFiROlrAgKg&BR%z3sgo(N%URbenRSjLyy"
        b"<1K_(jFe9$)A=$Q4T5FOh8jF^FcqC|_M+uurD_`s0Gdt*^36CmXw;2!@79kLX*FG|Pq$?+ML)_-_j^Ri!Fp)1AOxv>ZXdn1CvQ(%"
        b"R~leQ>To$i#|<3X+rs7Z3lRhv2ybfcb0OtL_B``9!MsM+ChJ4Pl6#G@3af~a^<qwMWkxc|tswKu8D?upOK(rDMj*9HR>4JXPGe<s"
        b"Y&_5wQVdU?KmXYi^NtYibG<nzHtzVBu;S<oP43^1@%yuKH*ZAn+?KLNu?Y;U4=fxdsQ$8r%Oy#Z)`c=@nJAOu=B~{!6j=E-`q9B1"
        b"bb*@(cCR!ccq}o&vb<;Ua8!SCCh#s52-4|$ZRs#nKBpH^EMkSbAehBK7y-ALg<!N=W`r!mJo*>qb$H*f(!c7k6ao)>aC&?0OWWvk"
        b"ZP&7r?tM!B$1Yx0zAD-GU43zOn=?bprue%=_{|Yp3DN7&Wb)vmt!V6uJrdXT`Qnrhi@rhZWhwmOb9anKX><|*#$u8Y@<6MNZzGj~"
        b"&&3-bn86ZPW*pseJ`*F7`#`c3(`VNnYF}&o{WEI%u}yTp^U{*ikDt}O@55(iNOB7W;j<D0Gop}qn+SBjImzjTB%0S^S)C^=0E1}x"
        b"70L~L*$KaW-1(Ra>hl=ixe?wMv+TV>Vjl>ri3Lt13%?7*QrU2He->|vwLcV7AJSjV%}WW4j7PbO;uEPc{tlStZEmCi7Haj_<pJC_"
        b"NdxH2^|A@qYhg^Ak*5LjHVxi6y?{);c?UI9w<p!T4BH3J(Ot_2JB6j-Wb({)r}l~OF76E(8g6WZfC6!`k(&}=>kl;d*s3<CF;QT="
        b"&xvMjl#GtY5`iRnq9B1$gU^RXAq4CwkS!S-wMFjz@GyKm1#l%Dj$f;N`sogzhO={5e8+$w&%BQ{_ul>QT3(y;C1D-ZJs4^2CU&xt"
        b"(jgg*PIxa2#2b@A!<BZds@`=$ZhkZkSDZ!YzxV&~8(^%-zU%DW^m@+*{DT40t9Wm0*wLEqpvG+CER&fajDCya!bLPXi1B0?(Yw7j"
        b"->JyL<Skygch*<!gTCoPx`gRIQaE6`amOzf#FciLXyRzI&iPRLBJS1->Ab=MF&mD_0a>fDsRKxWYjEGv_7d_Xv`g6sZ>RAYyrPn&"
        b"E%U-vo7}>4jl12$wH4!<z{_s?E?~nZN;FCvarXb2nTWQELUBv)x^1#<_0VXN@$0zm(NBpw#j$Fam<@JJsYQ6KP+}PYe4OyIvhVIL"
        b"7{rYA2?R30as(9%K@o9i5E~DLI?2wyd-^0RWC<<*BVuQ~H|9vEiMb@zCa6S`vFv>!rOyq~22C?t4#MnF_Ab6s0iR8cR;g0NQm0y^"
        b"2nCTu5?5I5oF!hIr)>HmG?V#ra?l(1ctB$|HW6sASsV9NBD-A|#inv?F+?Q2x_map&%pypO*IgpI;bdFJfWkm9J1I8&`R^r;WYFO"
        b"f=ktzHLqxaFfYo+(5=^)6&pO3-oYfN5cLafD4?=EqC}@QEhieP>~(YlQ_!e=r>@{$)zWjf%!rHqQ&<?9>Xg(t;|ew(z1;7eqkT_w"
        b"y*_T8_A*}=+;=`<i80mDur$HO%MMw%L<|z(9Z=A$@Mc|(Gp%`69h@8CPdNN6R0l5ib&8uUhs?2!H`3d!b}DW}j=R1$Xwg8?o;#b;"
        b"&6!&!g1FED5mhL1k*7;$_F(RujZQ+uaDuVB_ko_*6J&3WuH_z1T5#<fDQPs}`<28h5X=59zz^u;;z^Ed7U&o=GT1g;Xq01uivV=_"
        b"*9YtFUIFX=y#w>luya>cFB-^caa{D|LdZN;nQTttKl;d7j`w5_t;2aVsMymJ7ZuE-{!35;K@KtxR7TVIX6C$ftKkJ1u7K!V>cz(&"
        b"t<l2n*bk1vb_=X+t=TYTp0C&3zflqXd2RSiXO`?P2g|Y>OA&KvY$6+EdJ9txadGct+G@|EM#tzsWv^eHcKVpud4n4gRJvYX-l45d"
        b"<3cqNrQn4KNB7%7r<YT7XHsl~hAAOX4gh8K;MvT8@Jp{vnghClh)O%bA|HrnSVS6nU;4A9Ib5uL?8IBk@|fb{K<!TV-N<52rWEg+"
        b"l~lQnj4y==(V~zha)(pt7RP*zZT^SSh<&0>D(gGB63&bqFS3{J?qc>j=en(PuPf?v{MMhb?Cm_mWylv=JDFl_;;axRaxQDT2AMiG"
        b"J~0?QLQSBqf0Wk{aA-xn<G1wOPQ=UHkq3<s3@}G_q=WYN*8DqUqko^j!iHfWiNX~`g*!}ZutC9%hvcNY=abI_)tz04vRM!}hrd7B"
        b"y!sYXqw<x$g`l(7<9$Sxb}d;Ej9`~&;Gv*r0R_aCH6m1mvPo-0llCJ*2S3bp;CXmG;%t1g=FC_{@>hDggQ38DZNTDaATYhCxB3pQ"
        b"#hMlZXOAsI5ba{LssofTEQy$!;;YJJWJYtWc|XAGw$RKtzVZxTinMjRkcHo33%^=r?!v|~(;VsENV{c%`OvTts2fy6t#wJj1>s;W"
        b"SOJ=NZVyhXZ*$VfxZP>4%a0FaK3x0q-dNHfw-=Qt2L~Lk!d8Zhn-2%cL3jgMw@Xn*jc}xpa8}I9W%xio(h3>^Va#r!BUd8)j!7&b"
        b"n;{Xp+q)`e2x3ovDln`^2_(cSr}n}BGeDML;c1?q>j_gZC8{N2F~XG?N5%ygSYp{+g?$qNYprFwE8G)buv>%QtdlnvU5tGYS4BT0"
        b"7bU4p3>>1$#g-1jBbV{4Y4!-D1&r$8l_+tLDib1965fF{mMq8*@o5$U5SR)bnMIwID^HGFUU`TOa<ac^5b-@Dx(jls>KKQpCekKI"
        b"o>jS(*qsbPdk~wzgQdbww?`dF>*ZYg*5MBgAuto=1K&kId6zO0YT%<$u{5&~Bk~p=5Y{gWNtXu}Fvw_H;IOyQ*T;(Rc2vAQyyIZ6"
        b"zHshw9M@vT&InZbtYW~qib9hGd}(&^fEOHNDkOVGhjD3DF*D;!F|$3QWm$N=UexVxsm8i*r@(pcrF+rX5{Y}9y(MmtcDPXlG#%Vb"
        b">|Y&CoSLMC6uW!VaS**IXtRf(2L$Bm29Sp%QPMCA6d}u5g`Hh*)B@QBmm`%8UfC}6az~wENdPdPn|y+qGg)T~&0u3a@NzDcFEikH"
        b"sA$t{GG64NCb`SvWt1Q(CcJJrI)sx<32@0M4iO^EJJSzfCpqOh3WbWErP`Lp+L*bk=*dE;sVkrc0Ac87nfVGov6(6cSy@^~i!m#_"
        b"0-sL>5%j(`#x}q*??VH*;@-zlC$v4~?8joJWA7%f3}>zYN1n;!vu5++jM+#dRbsav8)U}#|Nml1LJ!tncxv)+W^+8eRW5{prJMpN"
        b"W0hNgb(sZ;B@_71sH-UJ1VBn~Gy+7c1L%cFjwsBXVoe02T~ch=C<83h_V!RE*lm8WuVtQcND^zU^KXu_*<x7$agNk9T^$HM!D4fl"
        b"1I2uq&VuN`#_QcZOESIK3@*zg$2noVP>@2Z*f=}MQtwzAjGHDvzn<%2S=oCCu=mVlmZ*W{=fKB`txCxBN?Jw&*A^#c%z_BH#8h8L"
        b"QIJK#ro99)cqxwWVRj^wR&9f=Nx`?|ujCrol{i^KEkiI1kxGs)CqW5RSz-W{4wS&sB*J)#1s<X?NW;7+OGAPHxhkcElVp}GoyqC;"
        b"_aY9~lwUF?&<Zvg)Gmutgj=Fuq8x7_0bl~5om|*r3J~BM4#bhIU`ehV9c+W2m4ygc%O;fQ<yu`#gjsxrZA1j}GxVAi7q_EIn@-;="
        b"!CVzwuICI=`JQGxgc5IW1qox}m^Q(FnwpHN*?Ivb+5^oEccO+R?9WR{&G4Az?C&2qSY<}0xhMne5tvT-Olu=aZ7p&llWh559Tbl+"
        b"QWau863O-}VS~h$Sdk7-lG*!6ju`|TKicvpOE=0PO;&2X1!GyUo17gcl0f0|U{#`xmdOEm=-JL%2+$Uz&|<tZR2~#ND$%kKp?r*E"
        b"R++zdt5*^M{9=etaT%rqZqW$$$gq{Wg~eG(SzHX*j|!w9C`N8LNryv%(wIW9A_&AM`hfqh8dL)zToHxNvuR7Wv5FCQ1flo=t^(XV"
        b"2VjR;lVOUC<>H(?sX<~ZrAqB!)=<UHrC6$DFQg2gASW|9d~}$<Ll=p~O4e%-o-wXL&<Hh8%ux*onZ$(yX<)GDf~aVS3;@Tl6dqa#"
        b"od*pm0hlm}_CmBZ3}~c@EE14bfoYxkf?$(5!wRj46hV;|sXjpx=(;$dmR;;i8fs5Kc`Aa)alu>#2n!-Xa7=qofe}Y!X}ZuNJMAcG"
        b"kzT~{Wm%Ek#LmHT02~Rh!pM~d13;%jGI3H$v@W&?0Sjd*pi&$LL68E4WUCA}iU%KVistfzDuERnsM27qLMbyl#yFaUNT{4eLXlLS"
        b"a3~Sx?Ii$sWmtQ2odQsFIM!Jprc#Z3vY#u$8qc7jF>nhIK&VIYV`|M=Dld`T6QPm<P<R+tX#paznRI>x5sP%OWQ&6tcn_^JN~uHR"
        b"k#Z6h2TkNccwh*CXbTfEp%xXP{2(t0SW1OUl^ifoKw;~cA~Xo5azj9*fzAXcjtoKK%26)2tj~ocKAys0MRSm6%#Q3wqm5CuK%5O9"
        b"#qkDyiVfpU0Q>+0k%`gl;9Ys5G;&lt=C;$7|CWc--g2xFsoHWLY)1`xGIZ@e1l7jgC00vGZr0K$1i)`qr?rd^)w;?n6!v;cEnwH?"
        b"RG)bd9L;TTQr^n-eSTJsueLf8!Xk>sTteh@L!&N~?WiL(IudimRKIzU)Woblrn4g)N)Gg-+gAn-%sjdsx}rFLi(&Ps#3>RLj|vqG"
        b"sBNn}r~tC#I<Yo(MldOVus;X_LJJ2!=RO;HPf;_+-rRW(L>OsX=L9aODm!HVa<d}vFo3MS>>D~4K`ayyj3Gf8*Tlgp80#ysF%rxj"
        b"u$goe8S(dQ@HQE9E<zU<MAwx%Sgk>NZ3w-Ur-kXFkhV-VvNXIeyw*X&APWwZF06Zh(<KuCUBpUxUDuc!&x>FKkc{Dc+gsC}7)!m*"
        b"Cu)o{QlRy)1l$}>6Om;hHfl@tQjx2}GdPVV6m^d10vaJqnb<zZweKpS+nR(wHk{+{VJ*aY=T{Pw#ZCYxFYW&;JmBcJ?rVN@+_tef"
        b"&F3C`kiDkwIqnO!KfVe8o!JPsjM1z=!E%wrWh51O`5p-eaT~b)){FHCeS2p0+)E3T?zV&9C21aAjbLAy9~pO7ieZ5KwEZFs0!d9I"
        b"hLQlbJ+xLWl!pK!HK^?QE{@liQGHiRiGRo9oX)C7X63J`PQ&<jdqBD(14x3QbE$gt33GFUxBw)LQxFkoXY!DwhJO1^uMi=1*YNLx"
        b"{eic$$uOHU)I=(yU1mxsJS;C(5)6c6k8K^H4r+HP4?}Elwiy7r#)aJM1Zk-eTF&AHh4E+O)y+GOZ*iQt92gc$LvQ~xB-P;G8=zVn"
        b"U#evegv@OjSGiZMoA_kkv}@%(+r^cw4Gp(qt6;yo@|;jurmY+{g?(i?b(&+$WlH66O{qU4uHIob>n1+caP^{T)ie7;OGDS#>PQ+2"
        b"d3sQfKj#sEb#g+d6995943E*FEWiLH4GKaaQJSK?qbIE1i*7YDsWMf|k$zxW_V!z}Pn}{>@vio3=eJldaA$Mj!F67g5)+#ag#az^"
        b"tlmKWc&8Vw(@K#3Ai;-tae#ceGCc!u4G|zW$Cp}&WFS&Bf}Er#+hvLjWNSNUWfRdS)4=oR9IMZ2a5(zB8_r8vYgrfA;X}%<h=Om^"
        b"@@fH5pHW|DE=91JGPgwDW}sI#6z<Kt=IxV36QR|oLM3?@YKk!|nzG@9KQ=F$=moa6k4VU|yN9{vjf9ZHcu2ZRqb3t+XsFFScN_aJ"
        b"=I=fwbDEduBp~|UgYT{p>8(w>?;2dL-a8Nsj08iKrh2~MI13RYM@z62fPC2<up#N`GU*j>>9r-BiA0{Ijtji#x1>9EYKCHu84(pI"
        b"=W<kDP-VLe6G&GY`J_k?to5D4&i|w@z2Vx1)l6zSz&mF7<>evO3pz016al=6$-w(V!fFCExi&~|O0K8GsPUo$Hmt_CvUWqR)*s+8"
        b"zB!PAO8WWhrE&J$lB7K&>(Pe0$2B0mt(%t+>#R}gy?_c^3pgCtxO+$TN#@&P!szshj-246uz!UyNpcPBka<>EkFCe>?wa~iWj1h!"
        b"%NnE*>+R}k4;Qe3sl`NHFa8{OxGW<M4vKNQ$fNwOkra);W~pp?=OSO!`U&Ysh{#=$7-`0%AjT4c2nKXJ80H9lTk){)dEZ+*`(Bdq"
        b"ARrOQPjt=YgxsB+aeHWqbIAHiN}nlsMOUB{E~8qQ+<_jti)KYXfg1)#N91AZDRF0tju$B_6fW$M+;i9evrNhcu!2IwHo#b9u^^uT"
        b"R%B2R5KrYU8H%ERbsin*e7)7sCZ}<hFPMeWSS%SFIV@=yM8pBOJM$K1l)BX{CEDt}WH2@b3=g|@=|%@jbK@p@Xq#c_!eIgp*cM}-"
        b"7d+BGZX|6|o8{JT_2EXxq)u!GoS^A+<^rHV;KOrOq(05$jJ$1$AeS8x_;BZk;?AFR#rq?PDixn!X~7~HXX`B;{#j()4rO}?s5k%^"
        b";)L9)K*%@0ZHzGKd;3g2fB{Lw6@QX0IlI<#g*2-j(z-!`Scgk8#<3YWfE^}lS1uON>qSMQC5mcsLF39r&33&atBQgxELUG372W*S"
        b"#fMB&H+tH|&`|aqCCX<va`qsS0K?uVkQ@-Ajs<qbpO605EujM!_z_#J0RJD+t|bT9V^%;JY|nL~J_*zkV?d>ba)=6`ke~0M5vhB%"
        b"xTm{LzI1!;Eui<2eO0(1ELkuXE^xC%)3w);>-BCb5CaP2M=9NeC<x)3ue!O#c_(+hyP<COv+fE$q>tkd3dI{;Q2S<+5>1MbO}-X0"
        b"xUe8^M}>=v7K_tC=+rQa;JAARpfw;p2-7)1Jvf_Do$e_<3EUnMeO2J@mf>knUbq>DDlVi$glbz(yjBXpk(p5dnh!C_Mcgjl_kOlJ"
        b"ZBG1Yj1|arqF5gZ%Nr1sq*a=Dxed<#P##lAAky+Ytw{jZVn`F9FV8kiYO1LI7Tn^}w?}WL8C8u!1UkUKNvaYu1+(JXl@TBo-a|>`"
        b";^9^j08WU<OVN5u9EQrSdh6AOZEo_wqaq;aB8>?PRD#I9c5nkFL<VB0Ycccdt+Dw@)fDvIf?ufsStVou{UwA!J_2!DkjSfWAw^TT"
        b"9`%iDyT`~LuLFbA>8UECkDdre<`+<mP&mCBn@0*7orAgnQ`J+=k^F|aAAL@j0s$BRf>xXe$N^+pc1h`u6njiulr^rG774{dT<Rwr"
        b"y|d#DIM-#8^-#-AJ}U|ig@mGK3mwSl#_<)xJg<CiNTas|#KH4XT)l-H7zCoHYMs-BDbTap9oyw6I^>m`1smcCL_DWp-oc<oNS+rA"
        b"(^=@*0|}QTXmS1mYo<FB&nF^K(P%qBplzbj0LbwL<MRB{g7@r=@-XUH&a64E44Gc-UI%3<{1Gs&pC%Czz+;Hi2$f>4g;*XAKuDAK"
        b"CMZ<#7QXZo<q8jQ@w`IBCZtr5tjUb#qT!Z&Q~-<WuE$zH=z$=eCmL!+l1h~T5*<y_`#sQlS_Md!gc}%U2QR9F(H$6RXDIUoQQa9N"
        b"M;ljQ3qObzE8R)5cU=r<o2s-4ivXWfb>G?98?Z|085aX=x8+r^$W+5jIxo-=ql21o8a0}aBS@@4tjp}<^TFC!7E`Gr8KUM+RRb8X"
        b"wfj9Fz_7po0vt!>IVqXEEPSa8j;kfn<DH$r0dV6aX0RAQbwn#QFKyItL40pOx6UnV!AUgFUC-ADFeWs^oa_@3njnYDC}>xxFO`i2"
        b"q%-5}hKM{K5wJ{p-bkkTyX2zNNHa?LR6LbNVW~wp8i<d#2N7WePcW4NLlOY~@mh|14AK%va0xI;6q$1;{Lq$!QJ;Y3#HKPrFb(R1"
        b";)G(O^;$TLY$T(QB)KXKL$Zp3f-z({f(5cI0%AjHLVGzMo48xaof%IEq&p!96ui_D2h}PyXbK$-5C^z~Q86?;+7e1~5#q5_m4SAa"
        b"vD06pwz(u`1Xd2@YpC9AjU^u}fLl|n6;iI!-~%%mc)$<}4_#}K>T2T3@Sf_H9;)76#Q?KWWHXl2q;_<JYXD4`fiEYaX>Md+mfnaa"
        b"P(g4A7=;8P5kNW+W``6*bvzWBNMXn@D6t^G*+Wkv#o<^Gt}TP^LBWtY90U}NKv9Tb00_w?p_xR0O5v>4BPdWj#)*tqp-^ZWA1g;9"
        b"-W33&s9;ot3_%Bw;cPVh8elr*5B0@ohraUDy5ycgNYEyrs2<>6l<dUoZm^_#fRvYdFXqXHQC-Js3wi7uT6BlE)p4hY2nt%R0*k?("
        b"u*z+fk^_nM+t)rW7`aoc8;bwp--rD`TIau5^(tiUf{}NC>w93mLuPhU5iV-y6FL@`zgb>}mWkjL<C+yv;D`95CAym8k!ITCl_n2v"
        b"Q8n0elG9at7-SBRY3__BS)RV0N?HL^YeFGKNl8*~GgvLQPAAc@=-F2#;q^zm1vfMQ`v~e!So@6)y|Ck^42taXjk?7sC66IrAp+Iz"
        b"mKIKYUb0K4Q7;E#2uorjr37=7@5t1P+uqKlNponW3x1At#}h(NT<V1UNU*}4&lq>z<A0}fNsCk`u6Feoq}o?>^1R*krW|`rjHQL0"
        b"I)bn})ZUKu-^Kxb!ZL2&D)T}@`lV2ZX<PQ~^Q^0Ll-Vg9mh#Z9C<=QH@f(XDq{$Pox&qmKV1M=ZN~?;{&(~|5iyxcP3YpQZ%_$L}"
        b"lK{8GD$tU9wZs+8{55w>#f2v8MQo}>|JVc;8?5?6=>AH({nH7f2k)1--`G3nfOEWlAUZQH!uGs6p8(zDz7ZM?8twzFN{P2AwSebi"
        b"+~QHaC{B1gErdeD%;WjZ@qg|3A4Yfh#htJ<h4o$jl&CE~t!xr)GGT2=Z$o7cTCgq5jS*oPic#37JJP602ml{@r>6t1@w)kFqT)nA"
        b"h;+t-Fxl1yNPw+8&sk6Mce?4~G#uXGn=CYok1*1!<=CBT(o7cKbW+e9hgW_8GIqWx+53k@p~O&V$O?1~yB3zAkrMpZ^YJoRJj9U<"
        b"MhTsu5fHW$5KNY$$cTR5O>I!y$!B%@cWwLhOEV<cqL^b**0DRHE)sCbN9t)q#*d&QSy9d?sL;xu6$;hC;r3zciT~CnY^ObbP@Nd?"
        b"Lq68^JZ;to+kB=wA&MOoO#JCV!(qf~XD*6LlKWVD7CS|XB7ClV3Ub}3*hZZ7jXck>l<aM_p;bfZw!`8PKEL)i41mZ%+w3=qXu5Di"
        b"G8qOXz@bOAVXeW*>;sNPy{l@O+jWZolxS4{doVR*k62DemG?ArYWCztR+Ravp+W%^$Obb*U$)qlT`b1O_-IKPwa&@L>+jA4g&Z#h"
        b"28|zk<702*>`z!>SX5xaWdr3(0D;j&-SS~V0vF!U#<#A@PBngh*_v~G)#>{)RxvILD&oh1-nIk?f*}Qj+oJ7xR_a!tMP3nR^Fr2G"
        b"3{+wf$H{wLH1mVK{tx2T+CXYAOHmab(tWTYB1dKgrBW4yWzncxYg*}91%s2GHhx(!`p4fP?se`H+e%%}n&%60+lbtiW^6+W+~^MW"
        b"vM+wAnzsq-8r$AT^HCz6I(Om2xrzLX$KY0W{kQ-JFxOwkbZUn~sU&M3=4XLpI3!_sFTg=sU~;sKp)M|T(V@CN1#CG?Q`fd`={b3i"
        b"AKvN$vjHI>_Mm}EZEoAjYop2M!s;&SkYD(_rB!#4_`--ib2}}zlxRvzg`v<e4>kCpD|uP|satWHMJgT6t)F$SNG4)n#c50XKu+ab"
        b"yyR1$!=(nT4;0SWRm)d~J2p5imZlqDe`@`PN%9DQVF<x{my5XP=}x%bO8?*fI|9h2EG2(fHhm$JZb`3Owc`B+FC&*L6jgh9jH3ZA"
        b"8A2}`PVaBqL?MbZ@3@EMs37cd`2X7Z4)D0DqwRZc-F~<C-n({J(n>4ss`uWlE?M1GvTRwl+<Wi6V;gL61ygLgjlon?LP?0}fe;`e"
        b"0g{jq2>+^ClC4U}SN<>eaZ$Oa&6zXvzB6-{8UqZgLTX#sPKM5z=2SL!u(_;)=PMCcN1ON+RQJ&Fuf%&_GORhLN;!mui{LA!Jy=wL"
        b"?dMVWJKKFJl`C0r;Gr+q75n#gUZ3f>(6OoUyN}OuPakjUQbtBZCbk!c3FKX=I4aVM)9+KKrY1U$D&~m_=S8P$9`}_dZ&(x%68<fW"
        b"Fb3DF5Co8v%PTG)y;h@3u*h?!SCosHv045_$6%L3DpXMSSYz~Ukt<X?KUkL0sSKp<yMy-mM)jrb?%Xspp$n6leXjGxi_&*+$S<eG"
        b"mM9-~pS@cBdxy$etxK?_PBRM_Gxa`Q=F2;{JGn~$SDwl{s`GPY(W&z)8gOP!9yf&0Orj}$#xCLAu$k|gk(ejk>!jqD)+>-1d>t?;"
        b"NOQsL7pdv;ti}KtJw>9j5SVcR>Mah5=6KvGLal;Qa;DQ!%8hEzWGs&Ih!`eCfD7n!2Q?p;3JqMx`6UTgQYVM1%*Mku(?&?dDi;_8"
        b"1x{LC;_6G9cuD45&-2d`Iok^1Tt!GTKT*vxNn|#v^#vucZxzu`+$BE7HfiDu52uN(R)e@X&5?w`%u4a(WEK@mq#2V+WPGWTB8a<3"
        b"Bx6o{)jlI9vLG*+M^$LpAx%~_0<KYZZ_;Je*6(U>n~SLLlbj=IRzytlGCN{Xi8Fg+m07$NH9FW@EIchL)`U~{GM-*qY_*k5g-Bkg"
        b"3NA99bN;my0&>4f#WmH1D**zrsn?m24uiMcZL3G}R6HjireO~)q!}=(aW<pamO%-ES}6xtDH>{JNpu^v#AJ&VN;Ra7QoXxf2Jh-B"
        b"FtB)xl;umNWNCRAMND$296hB&ArQ#Wc@3_7ErV%-LZgcHQUhNqizH}jSDH4GXEw-K0f_>ME1|>5gfvymwCh|L)yfl?k0ls2A)*w9"
        b"!YJ2;v$+DhPMoa5^-u#M6fjUorSq{2VzV?^N0%UpTj!AS>dtGslq<@Yy!Y^l6!a2*17DhLn!41^SsFXJ<Rs;p@`T-UK3NmzGkGDc"
        b"QySq$*%#lqcKyBg@4DM{DtW_<EdRyzfj@uxnn|_oy5nkuC}Ez1yt7o0`pb+32|QWmJa<%i%xb@e8a3a(iD}z3qv7?>_v+EFUhe#o"
        b"%P41PmKLXMz>8gsxJe~<9I{R>yQeLj7hOdNn+lb5M7Ak;W7%@<uk6`>J}aB5xSSlaz2mFBSM>Y1ZR<?aI;91x8W?R`A_O+8AqrF6"
        b"6RBcEV>Do&|2(_y()8&sFE)KV<7E8I#=q&@?q_ma=5H__yuO2?`0FB+Q>r<miZwBk-WTR3?^olf^lE8h?LXf+SGVqCkoYdDt*H2#"
        b"&i|8w3OXMDQdz&EXxAr6b6hK)tB?v0FH|~6mb0GMWXb$+>B5Kau0GR#DEUu~t;!3RTB~1Pr+cs<u=F4(W?tGPWZ;X6z08xDEl1q1"
        b"M0vfrTz$SKXSeO%65np<YcOMW>0iY}ZBp60h0d5ptL*J%9cP{?eDc{DSFVfirZsV<@Y*9GS571lGYU>FZ`j@S?Sm=Xi{&q*<TTfO"
        b"edI%s^RV9Qg45?s(Hj&|_DcufW{`7a`FmFT!%1}%hQpMO?~c9AU1f~9oc*C!a98vnp5|i?pIP)*^@+_0bZ7yqt2FYZ=G<4p3yU*}"
        b"wK$zox13{hP0{{E{zZL9(v>rz?=9w5J3D7QJ+r#R!&9#_M&#&mYraPy)4~+KM$Cw&Be*Jr!G*xD=0>~rJpHcr_?!c@BUyU!etXsr"
        b")8A~ov^^)bR<@pC3FW@HR4pdELqS!x<WWT?sa+(|eft{kB6<JmirqKvx&Hneh8qj5lC*{PN1_|~O5f~=dt-bCarF9p)NSs}I#_ie"
        b"GqpP1>Osx#{!n+y$7lUmt<77sLj8cr!_By%meantP{m0h=lGWFx-03Jl7uuCD_`qNR6<q=iZkrIZwK!fTR7(*XZWRtXH*N%o{9c^"
        b"ac<Qe+LbT~C_4(|lM~!lB!S0PL^TAIHW*NdC3l^8Xa666wCxk|_}Q-<ehNeATV6iIZukE&XXApp1N*N+_Btc4jd`fp8HGTAig0NP"
        b"_2E}dd58bJW|P9*?0b$m&GV~Q5M1~L37&}Z-@&Qy|AIEn+Fr19p(*|70`4Z83QhDWFuIFve$TYz_?|NFxfdQ>zH{j`<@znZJGJc}"
        b"XKULz=`B@VS}MV6RPRgWaKjYH_H0$M$6J%~<B}&1zUaD(|7mOX`z1?gp-=tk4ga3Z{4cld%Fmu^yYcWQ8^#YO$|DYW3PK~aN|($_"
        b"5>TeTnT3#>_u<mjx$@{;m}CC5L`!2_VDHD4oubvQWrrYxc!rLlPi?NaaGbYlX=RX$A>`Z!+V(3mpLcJ)`@V(LOCDoFia{|Sj^A|0"
        b"CFDNF#yx3kr#>xf&o=AYD={fIsVb67K`4c*?mymeaFz7>Yr^$`yobIPxVJs9|AFoAKUMt=5!Z^RS1?N+2w^A+_IF{fY(sg0lxt^`"
        b"$lb3oE7%g*yi*>}_r;-)#eXIRt`2%sqL}ei*QPM#z4PvGLC!9MtE}}(MzT#B5}?u9U$)49@B6-%Tt=4_O}bXVe!St7J3$d~^%Zw<"
        b"`N4V4(DYpx!?M(itB9G%j`-{deKOrje(QU6;rA<?WXNj4l$8BN^7j-9%Yi$tY9(QQ{kK@#=6vLiZCwN<)XQ#uzax+%E0)R`kVv8s"
        b"S{oX({rLL#IDwoasx9WZRSU}lH(agQ^{~IczGv|p3<}4eh!wiGwA!QTZM-N{O(&}ZGuItdK6}^v?BX-8EQ)c@UrYNo%0b&Z)gmo>"
        b"^e!yEm`yKhP{yUAbBJG7%zV|MLh*-AJv`g&o^+Xb^YY~n+Ov<MhaV4Tmk9hUs^oIo&e)u1X5&W>UeV~63YzepzVZgYJ&D3EO+L2h"
        b"$-NKU^TD6ytcjSk85DoSN?wxtz#VI*t>hCI!yRc{NZ|%{K@oWm8JV{sVwC}6;FFTYjL=V1ul&{$$5Q0|<q72~`=N&(1zGy_5`|+`"
        b"){Nyba}=qPz^W|QFH7f?$wEtU55ab=|NGp==0>mVZ?pIOTK8huCRO2u1KAcuvL%G!ckQN4ebCA_%!r&5O^FX@6X(5&B?g}JY1_vI"
        b">({0Jjd<+r2?wol(G#nfTJqd1KL-;&w4m74R8kS+oV#RO+GctU&jaZ0u$BTf`zlG<gN8n`dqvYfwj{*I*r<2tx>iR>c2!cAa~|Xz"
        b"iOQSy-iEow*|9PW%p){ZVFb%1!z8aO*5uzK`p9<po_($B(%;#tyv9}N`AaH0zJU3Tbi*{QP-Ex-`P8U`vBnl-z!Mum5j_=Ie~6KI"
        b"<It>Aoq;o{>JPt?Rctc8-7F~VFtFK-7^6-#CGMoDgq~iE#2^-SnO%%x=!5)5?q6LC6=(MxjJIkS1(T9Yv#v3k*oYPIT9P2`@gGy;"
        b")-NNH*~wm-xzTZq^hD4(%JrO5-e>A#nWsP9a=$^bB{pQ1qjszJ{Z;iMyvX7TUB6ThGL{@=g(7BSq$Fgj_YRQGeY|px|CRfm$ELU4"
        b"OB_uC^2ulKnY|_CE<8SL18GoE^o#QC+(LYVCR9(WcDEMkj3o|&LB<gVn|+!hhwd%P$}Dc26<h3WXfdWSJ3s28*v^-FHJm)}{K=1L"
        b"Q_1;e<w6BW$;;u-KXd2=8khFhX-_4t473GKo`0HlVnM>!U7$6#dOBv`l$sbf-ARNs1!yQs+9)u^C+cwg3Ob`CC*>}Ne~;c{np)Pi"
        b"v_MtpExnA2Wl8Ck1*(*MXs#(mp!2*<hK6cXMz<tZsKw5;o5BUTzk6hBhziElrdFeQD=M~TN}hb`4-42|r7^QpI$2z=o&u{2GVCx@"
        b"gBPSP);a3<DXNnNZQtMRKTn0e_&7{qrOZvu{~>>A-YQOmH47@>VDa8L?E!Wer3T^F(8MeUCGyEbA{IVt2`b2_pH8`w6CDw~_%0TL"
        b"?hg1$XhoBpzRhK5rcUdG<+W<IEZoAT;VDQdR5zLA?aXGhHxzeLSG<)xQ!QrCVm_Y?KU)cQFxI6poQmQ^D^JF(s&g7UBWoy-Ka%d_"
        b"%iD-%<M&JtwUAL0Why@6Z6FtPc@umIi*SEJ2%C*2APNm1#mzz#ktcE?uJBD}cri8d*|)aDZ;cEQb>dd5+n}&R-{VpA`=I8HW=JcD"
        b"Q~LJ{9AYfQOGH`1b(MMA_QllrYR~CY#~DwXA8Pzfp`7X=T9%R|1S>87oX^-PvLiwoo*Cv~$`U*baTE?TzG#0vU1D0Xb!JLqWX1-Q"
        b"nqd04X3;A1ZugYQ>D6=@mg4dhq;lD|Xy-CTJXDzHPgO7Uo|N59m8^VC%WPY+E}}R)J2oSB!9B5QmEjc&pCS`5r`Ib=k7Z4pq>G?I"
        b"-q|pc4jVagTjoR4;|tT^eKC7{c!(hi%1=H>+a5(#hB2Zp$(K1PU231&BsD5CIWmf%T!eYEk*L$xLln70Q+d<QnCe#Vfr0{d<NSpN"
        b"GNlCWdNGS)vj{B?LFSSIsj`~IwP5N{k=QCl%a#|GZML_fONbqG&Wxp<2To+}K2YLqsmj^+%mYvPoM=dVMtC~iZX>-6`)rn*OK=oP"
        b"+?fTBubqlp!Y;DxXmj9=+9{$I+H|BwH@zS-)tsw{lRF%eBmsqER(d2zn43i?_|CS@KkyS-l#JNl*JP#2PRM+75cs$WB3CI3QaM#K"
        b"Pt)&2DDqZ(wmOAL!?jkvPKqI97&m1m9-pU6!*^{;ol<O9LWLej0k)t`!DI<+c<oa6-PY1@-ByX&sMkwjmjW`Q2)l+I%9$y!(n6PY"
        b"6z5LPiON+m6m<I4LZL)BY1Xl$6vc`_aZG#@Uy|j3cwUJC7r=g#Tr5z+`aCW#Jk8gllPZqq0E0~9ZpdXriW)huNztf?HFnmvm`l`Y"
        b"IMsoWJeV&vg)synavBQ!rH{5d1-0P<Iu=5PSv1kP38gC>k;^#z8AjY7rwQi?Nh(i_A$E+3Ii>u1PlyoDa7TT|D$7@uMHr;AG-HH0"
        b"JW|9Z{n-{58ApxZ;x!c(%FJ{j4TY$p;3&jAhLja$U{vH8-0RF3i{gPxX}+mkX}n)WOUBWLm534{s0KGBJ}4fl1`%2~VRWq-;4}>+"
        b"vPNumPz^RSBJ&e;3Kgh%bPW?RBW^Y(VyAHflVM2&h0aE#bWB0a(y(BIR%o=^aRtp=4#i-bqQZjWbBF328mdU*gcURiSE`JT5a8u}"
        b"4GoAyOsWy)qfDFzF&UOrCzA>hn9!~98DvvXHA3JtE{{YgdWw=|QV8NAVqqHEX`4B(<>0A>#Z{BY^s|hFu$PzUotk(=c(uyM;CS9!"
        b"5U><k%cm?j_9;hsbe}4^<l$%To^f#v=k=QDGLz*E_zFCA%Igc;wAF9woQPN;Z(4Ru`-`g!Bz`pueZh&Zd$jfad~zH2_}(|qo{nGp"
        b"s|>vA-KvL=>$A8S6-|Dr^>MW2ZkTNgZ>gAF7{Pen*ZLKidm!<SENOJy!?P21KX%t=MZf+sgq9HISg~4va&hYn2VGcv>Xo3}PKwec"
        b"4X*ODMNdEX<9EOR17#jZmK}O}Yk@^xCrmyVx~7(MXf+}_-KBfn^X&K3WlAj9y{uxU?=7>cNsz03;!f)q&iELzxUdlq<DbuaVB5^b"
        b"((2ZSNxx1HAq<86%d?9a<vW(Vy{S1alV0tP=au_RH-yUlf(ZLO_8-~YyFbtA`0QSm(bO5CWmRUDJDd2)uSS~L1_zDu!Q<~-IhQvl"
        b"=JG4A)Ui{D105Ico_T-dBm*U$5<q#}Q>z}@n6w~0Gf?_QrEVA9yk^p#W4pSJgsguxJf$i&;@8{1RKI*}d%O*;i2UT}tFS)dRUEBW"
        b"rrKm#c8vhL@j%X6S%Qm`=YnZV+?s`TcQ=`*Oje{Xtf!F>mpGUc@~7{=`R$$^hkp|dWlIDLvq@1xCfBI1&vrKGJoYl{{&;D@vh|k8"
        b"^ke9fkk!=ISWo_5^_(RO8<}i0^3~jDl7D~VxufQ{0!Lm6T^b2jYf4-XrC+}eVXbpHl2;e+Fz&t#{(Mh}cUwW~k*!POv)vqX;iRxB"
        b"Rv%ZgvNP7Qtbt$i@Z+hPc0&8@w>-t{qSWo`tV}vou-vj$e<O}g%aM@JY&i3L%Fd|O=8Nfwx0p7$4iT`!iO;_%L#LXO4`!&<4WCRo"
        b"^p1{6rA5VgV&y4X*(6SUXj;pUYi35s)-7lzSr<$`Mc`iZA_**xG*aX)VBN7`{+sq$%iYIX17H2>zE?s6%|3m65zAgyhO=0KIigD&"
        b"2u=KgIuRE5`Ulk<mcQ;!ZuWckXJlIVFrdoQ&T1ZiyIxFG=FE!HQL#+ktGVc!PS@f_k(*#sG1VzWc!{E^0$-qBNK+#ob6RM^VVO*$"
        b"z%fWb1F2bgy0G&?*H;g>K5_TqkM>nsxyDdfbsCB-B5Vxh{@2YWo+5?%<A!_cg{{rBhN#c=ibDIYXmw7IfFg;tDdx$9&DxsEq)bb_"
        b"mMjE0?Qf{ish&bDg^Iux`fa6$Kzxla!CLFh)>A?<l;Xs_-$R_G7)L<hCt3HcFV~g7v^e#b=tCqg-0hxxPW;Pz6H}uFJ`(}IAlV^0"
        b"j1rucFFYoi1U*4N_z*^|G?7;#F_g;S@i#r&x_JLb#^&h@-h&p;f|NTjg;QLk<0!)sA%<#KPEOs`Y3)kLgB#)x2patvRy|bq)ir#M"
        b"4UeG{cqn;{ImIKa%%yET=UodaE%KavS|%+rF*E^DV)!Ji_PYFh${F>>4Ugs>tpd?($}eZAnwipcs%R-1#x*X?dOw98lTy_2Ze;oL"
        b"X~i7?x)YukVbUhS3P`akCG-*bHh!LN{#m*|@s~x4QhK_9=c3P7+L=-h{?1dZFsuYgMQfu<{aS>0(9P!7W#vq<8(_i>*sr!x|GYa7"
        b"b3s#hQFB*?o=&|Ko+N6^N;sIT16l!_<4z2>|FJIgnzF;6rAr5Ty_H6nQ`|YGipuC>b6ORXIrBu<><`zO9`F@eEvw2SW`vq5*+_m`"
        b"f<eth*&uhJR;Ocd<6qiLc=Q`qugeu8p)RwW*pUSBd8#aMB4@qy7v?1Iiq0l;x*tgM?tNca_Z%)#X{e5-vPjadx?grWLRc1(S)9Ph"
        b"0^6oB7mIUv4nAApwCAQuB40cxI!U7Q6OZMj=#7xvo^Hakxe)LsXW==M8>FW^bt{~vZChBTf{sOA4c+EthnOUBkXWlEnDQ!R`ucfZ"
        b"3+M3CJOo-F8>nb!<~Iu>{BGD8)gG!imBK6xc{B;@cnO7&xWq_2n_VX5MEl54iYzrU&r;w1tTSU;9eZ|0c}zi*#6GRcZKg+A*@+L^"
        b"SeYJc*y0QOt`)4fw1XO96DQvZAsme)JlV;k{<b<XHuuRb*JCl*rI*2Oqb{l-UmI_aV>7WpKKl6la_4&gfi=F>5=5hjrwY^<w#2OP"
        b"MvG92KMu%!$_QyRMc*`iwPbtOyf`UbB;g1c8kI_d>u6DGEQcC&SOO#6uPyMe#S}CgV}<w?l<1%$VKAXG(p?rgVd0Uw#B=TfsW8M%"
        b"8ZyGrFrE#{j1=%GW(J+$kainP$*Ob5J6H)uR4#?}D#D}Y2rych%>gSiVGz{BI*5$sv!T)mI+n}VVVY<h2Q$QG28W^$c(u9=ggUiI"
        b"XyR5-6yYSBknvC^)h&&s(?rTN3R}t2@|<pirqNA6;Y^_xQUbtr;efy$!g!n^3KxS&*cD3G$y97A3!}mqU?CztBD4t!8a3#9U_M2Q"
        b"coOtf8^<M;QV<A1=puwpHApcEKpAW*jYq+$1cq{8x`moSr%uIn9rF`jzO$q5!0y`TIjTtiWpd@UH~*wsM0t5d*qL<85xViIP<Kp0"
        b"NE+KI!MFe{R=f1<Pp{NHsNoeTrzHOEfgj`6Dz3v<lHZk;vC49fs(e+kU0Z)um{S>HW7tqVjo>)`a=y_rGo>m~^U3ODZnbke-FWOW"
        b"aq^WHvq<ubE3Y2;>f0^J{>d*y$?OQtjMN)28C&$`H_v`y4xEdpR=&Lz525=~&FNh!?9TU!vzmEpXUZsSkA}bclG1I@$WgE2$>|jA"
        b"!;bKC7d~Y8=T58q$8V2O*Kcd9dp2fkWtKk_S6Q%CRbBp=kT|XdrZ}k#gvmgW9B5O?wcG+b|83`rhO4U99igmjduO5=(LP_CL5W#e"
        b"Yg?e)vtv_-+70KX=7qv6)!$~V&R7_lzwoi|Z2a=|fJ^<u)3ML<_c(N+tz}aa!{oZCjIBzELY`pPl1xsHBP8?g75CF$yl~PZ*<#9_"
        b"6~HZ5@Hn`gQJGFjBkJRqH?rhKB%~zOG~{Le$BK3D#Gj7%c3JM!wu6GFKKR`V%ejB7IFP{6MwVJ<cIum$=^-8$S0RC+Qx^jT%he|z"
        b"H*=Vo<rfbhITX(TTc6*ZzHC}j@xqN!F4ts!rrhYt$MvKzW@=K-WgU&SnVlwwbv)|UwaE|8aZTR7Bq@m&3-KAHH~_pjGlT=!c>X~_"
        b"XkxoQ97fpKN_*70500CrMyCAs&U}nJ&mi-~gpw%%G=W7Iyx@C`M)TC}P)aC``)F|e)eqN*mrjk@{?FfU<7<W0DM?G0PgcNGI>S{H"
        b"f>#(6vgr>#*;wGpvXPhsq5Z1mr5OUtm*V5`bcE$HF%X#h2-5uOG{Ko>;E;3F*JL|>!=TSt7rGPKv?yA4fZdo|%gl>o!u-AaKHNRk"
        b"zOQWE^e+#JPwmgk){`U!6h4wF+Ns|bfJBBnm0AvLk9qrzhbDjY>*`5f^ZTh4Z80|6K@gBi$z|l`%IEUF*(!CCx@7yB=lD5oy8<L@"
        b"8SfFxX=&PH!cSslIO{UktelJ2=;#vW^WSd?FRqfmF{_%RjI0pAf!&GXIxaOZ2R!C}u!<c+gA(L*sawUV^6=2+stg8=&hZ%Y7{0bl"
        b"X_rg1VNotO7B~F9{jRv!^`~=Q$`>@`DONit*ZP{W=!BNLK%tpsG(fKVPk+z5H!18T&H5D_YL-Dgua@J&Da{ZRi-_$yk>|>qHtkuS"
        b"Dbf%g=LtPhAV^iT<FT>ySh!S7h`8*0hdw>_^r>mb?X&c`B=}(}MxWbK@1pIFwv<PjGHTg|f6P4LFwQECb~436EH{OrVJKWV#m6;K"
        b"*N%GQPyR;9qISY%rW|f_sUcBEq2Y-(2g81tP@eH@(H12j2}@H_AG1uest5^TqxvK2*ZyWp{ng8eOqa)GvVerC;AATWl(6VxRUFN}"
        b"F;47mP*w<hp}{{fWjI4@3@IZvhrCCphb)C;F2H?-Di4s;1vsgm;a+i3?-I?~%#do>`_lO=6BlKMh^?{{d#+3h<4QUr+=6yA$&b-k"
        b"EmDVhm5Z<Nq?fkYBJ16xj>JNhQks<+z2WKi;@)-Oyg08g)9m$dQA?3<4@H)gEDB{h%X#K7LL%kvqOM|IiBAw<afHro*8-KR?w=xr"
        b"Z9&w@5>gcjX&5{yNRj&(x%25wY#*IYp<Jq!N<`IjMP{JU(NSy?!MBm6P-GN?PnUAC)$waf1u~(`N@XzbDL3YE^?GiCh)!%?hJ~gJ"
        b"oiGHUvzv=j0zv(j@t6^OPQFX7qNe1SA;Kh6C;Aa5=_FA@iiibLfK`CySMrE>n`A$#f9n3KL)Z6Rzjywp%4YGgz3ixS5<$WF-7S*^"
        b"sR#{5m%AFP8zU~o9Xh{nnq=iaqZ#BmKUhU)_$}m}u`D>|Pcf!L&vh-dpSthZs;%z|v!*p?KDWnkPQ=Ug#i@mlX!+3h7WT^d$L3q;"
        b"-ncL2oOkDFL`|F!8UolT;||u^>br1(C(u%z`)p|Pxs~s8HtuBbrln#Wx{3}@ZV9hZJ$EIwDubC2=bySKzOaKHcf7h?5h7A-51liM"
        b"wN5Z?bHT4$+y4k&JpR_xms*!*D;_V2W8lmpi_&=HnN(9rRm3+B*gR9e;7&F@eJ{RQHcRV}s+mNsFz-0)iM71rm)|kHCJTRJ3Hkol"
        b"i(jm4*6+>c@)4&J)dxz}B~7<_&#8~d_0hoG@uTpv84eM`Ry)sbfOu=`>FHOh+KtVE=QJ;SZx~HEj}_U-@+EUw25u@vzmWUTcLx;3"
        b"AxfU?XpSXwZpZ25MUT=`Id*oTQ9$EJ(_hV-`ter&PETb!W7n+J%?U>vn22nzTP2ahUcKv+DUD|vHZt-co^-#Z@CJS?bJ?Rgzn(J5"
        b"4v{ECc~XHc|ApwvwL^u@M{@4m|LxMxI=d*?ba}j7!m`42p$ImAA-=I=kMUlvw<xk4+I{dZe{){_;Y^o}<JU<{2V(9$e{BH>Te`)t"
        b"mfgvEC;fory^Y6`lzB`8DmMUlZY%E)>1Tgao7EU{KgV3W`*rF@o>!(w%~(hZqfTDk;Q4lmR84T~m{Ys=;^&#kSsq;$d?MVN!AkkV"
        b"hOh@Z(+)L=HhGvtn$=6x*)F|#I5Y1^z9ddXH*W&|lDfrTWWC~HP-wLDeUQO^Uz}2N@rt7i69dU5M|Ry85v$&tof&Gqu9<VszS(|L"
        b"cnIIMqYE~8QO-yCg&RE)HGT#hZkeW}zO?#5?S;Fd^r;A&&_F1bUKRJ6{KLq<*o{n<7_!tB>(xMMv$EinCfY1h3E^ZP(<c#u&$oRe"
        b"iO+N|vy&8+nGz>UVWoUi&rE(HDOA_NMmB#2Z^PrQ^p?Gxx!x47-u6TcB<A8))rIo#+UFKWJSlv8`X*{l5)+6ld_Bi<mW-sBS$Kv%"
        b"?4om@*G%)n^J16yGiK=%M6Pt+{BqY@=HeE<fnGi7YQe#)_A2FZS?Z#Tzb^H}SC`rlHhd^Dp`9J`=ZlK^*@f4ryS~{Xt30$iUMx43"
        b"!PzjMFepr)>o44xq?lbQuUxsf<-#XTIb||~3}tbAQ`lTwI#(T2mDxqD&#hk(eIh>5_<SKXmSX6@g$@p)s>>#J`<m816k^S7kj>n?"
        b"l8lSE$nt|I%m`7vBDS`y!Kb3}L$YXuf;`e7U6d|(Rvr#l;B-_(7;H=}EY$esU5<N~v-}4#?AZJGjkk2lnL@4}Lz75E=@BAIsPy^@"
        b"#U^trD&6drx%lB{ZIwtqCW}%>YjKG#;(EnDKRGeqayd@9HA;K9q(qoh&8Xw>aIS&PQP8=Q;0$&koMni#KHBP8yWw$J6rV!~nG`I{"
        b"APNeY7DAa4x_&kprfStpy>Y)}mmp%N%s^8@PM8W<qO<-=%A6)JcVVMD=^dcITVHCA7kg-PDF{!BP$g0cQI%A#;Pb>xlG9ADZT_lM"
        b"j-Kd}Nd=f$E|kehx5KoN>S|T4f@hL8vI%2xjdT{NOyp=dbSWCk*DCg!LtW?nE?&4zf6Sw9N)Hr?5h_elQ3}dL15b)mwT)0@c<1R-"
        b"4j=a4H<@d<QN$=P3PdKDU)i`go36<*3d6T%`ijaJwBjvE87Rz<%UDWMsdu~9E_N|xL^OMzEeNTn^0SvM(z5HtbSZ<RFs(9<&n!qa"
        b"NObl&k-64FvMtO~lP|UdI$KQD=*85TZMA&1Sj%HfMN~ZY>?m>aX_UeSkc`8@gD$l*JtH;OE;Cwz)#P?aqpQoP42<trh=n{JO+|_+"
        b"d}b+R;&B`ZU>P-pD8sH*a)=lJ(QpI;Or;tMcZCAF!U$nZ36*V<5{On;7S9tBL5z=6nKVWOicm5HOcWz1n3hA8L;*@zg@nLSD$XZl"
        b"ssa}2(8mBOg~P;*LdX~+C149>Q=6k|*_G4Q>wmZdLGT6EeQ#fw!piZ6U()^X*Zm)z*y*eJXJxoq`CUk|bkQHhHd>-B7QXTJq#u^o"
        b"Jn{^dm6=QaWv-IAC+ca1zW|C{Y2k`@Zr$#Y?Q-wh<9=gD-kqzWB@3hf{7IN|(!CUXexdH~_tg?}bPH;$#SXFdh;}9ZvV7U<_dhIW"
        b")R<WbovQTDH0k?8ARd#MFn3C}mDq+Q+KXw08EpP<mdTp$6u+)(77}s>@nw7XYwBlckf+Ejk$l7id0h|P`Aa>|>4VQCDbxS<-UkIB"
        b"QXGKq`3h8N7wckyExC)#D`=j_KmCtInRNmgH_CuEZ>p@VY%Pk6MCEW8n(_Rx_lXdinl4aT{%LyKwkuGQOJVHzT_lHQewq^<D^gO|"
        b"9<@q7d#WB$P!Nr1&yFNVyf(k#vzd7Wf979kE*b6AisJKG0ZQOrr<a;=UkK`ZfI(a|y=j^Z;f_FOrHUs=j*jCjm}aXE)XiqM6r3!G"
        b"!dhy(G}18LvT&?@vU9Vfz!zO2&q1RSIrjz;hL0{bTXJ7g3Odwe9pCKc@Te_Hi3BB*J5fW}lfKB@gK1nQ%@E{yDVFo4^eJkot2{AP"
        b"zCXL_>(@yu)uLDtB~f5*cO=B3;2Ol0=h0efuCZ2dVOIn`MJt~>3$$Yrj8-6o3mD8h17ciH7s*)$5sz+M6~~T?AcQ$|5EsgyzDC0d"
        b"swN6MU`BX~cxD($M?__M7>R4FQAlL4ijihCB`VrDGLAyVF$y3Ri5p=)-_1m+3=Jt0%UYC1HY6lvJWNmMIDy!39>QkQ6@-F^&}dpF"
        b"B%<NCP+;c446#MbfDt-{$)KY_^2>+SkPK(@00bd&BU9`QT%5w2`q_i7*5&hFy0&Kb2XoVk9zUDx0d^Ay0?^Z%gs3jck(xg?)x1m)"
        b"wR(=-yJU+JcGKduHiTBQ`cE`$(Mpl-HRa1Y+BPnoEHx}(O90<XFaYwy+go0KzUlAs**gt_d6Vn;50kkHd#a0sSUByaS4)aAi}V2~"
        b"Cq+;nV*Ea|ZEKl(K9`g-iB5N2z!&BycQ3FyYbH;pJcEYk-H$QjbU^-Mf>xF^4WGN?z^+B1UqdT%HfciulTFDiB+Z_f{3p%#F~V8V"
        b"yQ9(?5+sm=k0i^^3%^q@uU^?@<ieuN=rtLzBM%AFgqUW>9kCr?ZK@Cj9ELDu%lR`t?MqKQRVxn7B31O%h){V{tUD)^qN)j8_?($%"
        b"PgTd!<ntNKCN0WvD+F0;uT#yC#Drvp2#E50OW;G6L!_Epldcsfu{@d(TE;^DTa(YfG?h@WBPbL}ByKC7|AhMC8oS8^q!`;`2K+Bv"
        b"$$r^Pe~w&8z<df4+iZ}0s*$qjQ7n{Tymg#W0Y7Qcs|bSBH&YkAYVyWov=GcbKjo^q%}ZAZPz6xtnrsvYgQ<07^BU-8vrO`_Nf0Vx"
        b"BDkj*mPldRy8?mJ&RnzJ#E{f$Nje@uJ4B^!&%J-wEbq2;vo3TcV;3DZ=~F3MX>0wH$+Q~_4kw*h^I)QQks5=f^z#q?aL1~9NC^{z"
        b"GpW<As6IV)CR)n?4Ejt{<=5X`w+blnB(vGNRTDTeuXgXc=|<v_-QL-=mZsdlm9jD(-oidX!9@bkSHDQK@@oF5uY*!i<DrD#wlD$*"
        b"nR>A@VltO^?Z?>MD(1Q<;5HhsCUeq+ix{RlV@v$h%;tuu)<8>=L!p5(EUGzgKd0I8K*lr&Aq!8EZQjj;Uz9~?=I{W&G5!We`#NOK"
        b"GRavQE4;!WYxyjxwTKsL(h94NR$P334<&<@8tdd7awTj`{(OCwi0)v8EhM(m60GxUDHM(tF_Kc@h42qCCJ&=asw8NlH+owTd{7a~"
        b"Eb#|$1HohK00(8VT+#N~k(ak-$RG|52aj~o)`%)4gJsmg+{p$^O^G->PlCZnBU?Z<FsSs%HXW7Bi8W1cVajlS3`wQ3q<oha!kKCk"
        b"au7y9%}i9G1m7SnKx+OH`1{EYe&naAam_xBtScs2MNcV`Fo5Bt$XBsg1XVm_K81B+wI9vOxie1iyJqgo^yD;reqC$`gjM^cv{Wt4"
        b"oi>#vwNV&!K3fZ0nCx%^!KA|!+F2}VHCRa9ZHT4{puZ~&S&jUR7oUCL1%ApJm&r>Y1s4nGym?5(=E`iL9$I}$<qQeu*=-+mX>lac"
        b"X(H-%L2AdG!kMWi31tQqW+tw3Vx`F(zin04M$-?Qt4~c`x``^9wHn({;D{Aey`|wTxs#Z?#Xi&0k=Pak%gJkPJKx;D1}RQTijYD("
        b"bLY)t-*_x3@j3$#5DdX60tFw?^C$Qq-Cy*6ImQDR5P*r`7cd06jTr#&;Eo2pIDCIFK&dc<zz7Urw5M(Fn>{ZB0LGdK4DjIa06}0F"
        b"Lc8bPJ&jx1k2?S0kO0AhBIx}V?QYQf9T=`9xcvvgfrAaO-tUm$_W<ho3yr6J_qzz(Ex4Y^!~L@Fks}y*X{1&3PrJJbgunyBhWncg"
        b"X$(f{A-D%f|JQwO05qob2JI{8X$|+R;<oNboxn{|gWml>#-(_-O0jo*Fx((uthP7X!Natg*lfT!1U8x&M_9syy6j&D_z7bCi7o&0"
        b"{KQ9ybRS(5K!eUsj|Ce;k?0Uc^zIY}z%Y9U55I}DpnZWcY|wdx;a)R2+JixO_asr!J1sC+X-Cu<f&hJrc#9Pt#h_Dyf6;Cm3?pC!"
        b"oxHUz74+FZ2t~$s+>mbTi1p3`9aY`?evW}&zW~GIJDhO$g0ViI2zt%pC=I)%gbw(tn>J+lQLtXyj6;Kc+(_^DIVBMEu6=%S<hc_!"
        b"`#}cp6Bu@Z{o@T-cK}9p5Xcy2xu<zhVZaby0T1u3Zo+~Q7lRB{7XU`|=7YTE2vP*M?d>Q68L}g{_cNLZkYT{ZkgmWO&S}8skJ@G|"
        b"Uj&chq$cc({>{(-X-7q+0s@B79@yKX!)VWc@Nnp6I6-lUpsfue)}Et;40sF}j1T-EB%t&dU3B1#k9cs0JvAhP24BW+&Jl)&0?#o3"
        b"DAGecg7e3)-h&B-95gV7reHzf-(5=3%{`zV5;MsEjt9-5fQo})7wAn3kKBG>N9iKi2w?^%-YdA99Bka$-2>XYodE#-3=E(XITziG"
        b"3&GHy9q$$b(npA(z6F6XrVsbXzNdYUtl<9k0E}Y>eKsHKHo>4zhx)e=8OQzwUkXkEfqGOJ?qi_6*a?Qg*h<*_3JkEm{p$e*$jB=m"
        b"-d4grAYv%O0Rub&2Jq<PBR!lmxDo&l!fq%SkM+LkU4tD^dXEh}#3z9<RiXDK<mOHzBU828VH*PaH+}HohX<cMaFg1B5j-n$ldr=F"
        b"G=zadV{ahbPgQ&R#{d|e&x|a?0mucQF>umtG6DVVhln3Q(D*iQD0a9ND1uQ9LO%lRQKLaecAUo_3=JX--MVqvp&^rl;feV#&<`QO"
        b"P^dNm*A4~_8GweW+<2@g7^JcAV3~vQu$5tu9T<n!jxY&iLca6%g$;yIz=UuSxD614@mP)_?s?n-A47mYF=7Em{C=$1+wivHC!k6&"
        b"vT!DH7=AjW1!JyotdP&ofTh8|&<~gharyVqf&bfKum1%7{+B)7Nt15p2l}HDgHX)KAvS=ay*3^j<nl%jB0vbG+eyOMpq|0aDC0;c"
        b"o*Mi$b)btuL8DPLjRhkVxCd85pf8I8#`F#d!27Tt-0!@`#v%agrk>y?Z-n9TgunY(;vlv-6poG%tPRc)!}{k04<SG!jz%D$e=`we"
        b"BqI-Q5d;P8lW>q52SpCX;Z%YQtd}}L$juDgc$6==KUgnuoDg2?<u*Ntb=*y;Loht(qrIatV+ikMHlR1LHi(psJ}P$G@W>cVf-@nY"
        b"zMNYR9UT{S=~I{9(Emi>8gkp_k0nQVAff}`ij+o3%JyV62kU6xzwpSj1wE2R`kD<@^3m4_dYJ<lbb>}b7+`ROW`OmN^Fg3-qT9j8"
        b"3LR4ihQqV)L_!IJ8ctw-1GaJEv;l#Cip!q}LAyyXhd0My%;sRCjfTsGjhnswJb(#|(FBH|e?{yQq!T}3J^#j$00jO23N*pL(h~fa"
        b"4)`Ay@^5`OfPx?}g7k!!(SZt^K1VfXe1;ozqXdlf6$ABzn86_TJ(h%Uf(Ca3RTvsbiono7fO&NL!$i9i@JP4&2Ln^@_u@limA6Ay"
        b"6zNW=pzuJG;WMwp{0zg<Zp;>Jh#|K|L&mU7DA652?@lCiXEC}_@5rp=)*lC_3ik{M_c;22Z1z}ojoQa$&_0L&#$^bDJO%HKwDw7O"
        b"d}g;B=AeTBA3SWj_%=-deemcuOFc?`Ne@0kdyrmVJQyC6M4<2h%tLNwgGPN&(4Y4LgYplf8G@d9pzt8Z32qI&-iBj)6&UUhvV&2r"
        b"EjExo1>-Z#U@$?2M-@`{kw8X@lfomY>3E<5ax>^VZtL1Zb-}oe@0i;U#)G54Ab2}+l4)ERWLzi$9tW<QAmaIXBAY+Aa|A#8Q2&Vp"
        b"{#zdgpn~30+Z|CGzWV6)^UUae9|y?oiFtUW@+OE0f@q+}z=Hm08r*NQMkxftVT5|~W%y<+4UCdspg}l-<Gm4rUi%Ng*t~_&lY+<k"
        b"V+Q>JfYFT^-kooU5wshl+?seFNqJ#}5*(!4d30A>Bha{Lb`S>9x?Km-SDgt)U^_#9g7?*Qquuoc;8rXFMsN-Yh3G9|=y#{%u>F0N"
        b"2S_je=otrr!Pum_8@lx2P#76cr8g2plRde1fOX@$A?gQ4jyiQCGSH*x{kH=8>p|fWYvg(&RTy@&`W+s$OCv3<ySpInLk5sFa?{U@"
        b"jN`gjj}E{ifPj8*Jo4G-)*rP0M8JdY7=Y0Vc0o^#2Yibkg?kUlNX>dC5=7D{bUVm_#|km@*Ln^K|AOJ+_dvM=f{(t4;iDNaIy@K{"
        b"wkxDxR(;|IW2Y=(xG%v0-#YJ+)epG|%5G8Yv0)P27l#D5((^Is1bn**A1xF$cm#Ot1r6;J3@%0<Z_ovX1`N#jVohK|RiI#inoIyh"
        b"+?K$fNOTNLER;61ZXHZ0t^CtU0$}h{rUy?j;s>CKmdy+U?k7~+3no^pF!cC<@oD+QmjiyLNF(?+zW!egt-=3@F8)J0{v(c`@4+Cf"
        b"Up&b0xV`rt;Ry5wLJ+vWR`T{(Z1=?=7#Zo_MfVM*Ahw4GyKgWQ{r4fXVLdIt`XVnQWd0Ep>bv+k9DWL}3xlECkx9SXzz5@l+nV>?"
        b"7{W%PV!{5=n^lOzLjrU(+A|~zd&}@}Pn>jQZ;1BaJ02;(F&a|t`8_fUpzFEY0FT52(0;xEMo^c*4)(S@W<NYfMuG9rEy!qi$2csn"
        b"L`K7qeV1Or$P8yxz&8?|9Ulq-@Te8eFa(Wut!j*#3iK9SGS;o(37XHJq0(|J><o>3VPMoN760NDtAEXFApea%>A$gW@ZUGH|C0|F"
        b"f~jb)N9a!z!ed4YIXw!B-!!5yJT_@&b=QdnT|@WHD)_eYqTz#!c+iw%gFHDHE51$*9viIx_SblBL9hl+J9=wX)^LMh#Lbix+?(wg"
        b"H6aIjKZ>G1A_bt4ojTOx8o|w~Oc(<2XwvDws0R<Ol^lVrbyr9ZXXS@+<M1%l4GhceDPw0q`hS89RFIBfpKtR+qa@~g<9*`@0gai*"
        b"98b{|fX8Xlz^J$L#u?`Mi4Q#1Z%6jd;HOz!c;a(`CpHH7S6}_#{4jgi1$t|G2@GNgP+#mDzI_jo?pkkvj#PY3@5$RhH!lO;5(Nq#"
        b"Y=A?zhLWMd0lRMM1%{8wp*<%C8L=vu+K;A@;jLN^<w8do9NcsS=<uN{0t{j~qbLe8Xwk!gM1a7<05W{E`)s`*V=+`rgX|F)YN>BO"
        b"g#aKU&lmxN=X`6GHvj`S1_zkT5N_H}f`^kD7z=HVmI4F)=6!<Z4~z?IgW>qg?SVyjlz{;RCTQEn`O+BC+JCL{TlMHRl09y?4gRI!"
        b"e|{Ja{_P|D=b2Ch4-Bea>#d->X}jP7{lR)l#K53P3m7g{H29)I{|6x41gwM1Co(>00B#9m44<4DI+daG8Z;(=M?6HM!R(3Ur$$}F"
        b"XtoIa6!i!H<;VBG|KW7kwhkZ{a2s?2gZUh|4g1{WKDWUm6d9m%;Fh2oHt^v9;FfS9<yKC0vmp+TAa`^GGmgQ-ySQN$2N`eNXqe{X"
        b"rZqoBYkpq+qQiq^3MhjHfT2O3o<<C2g&1^8UDeG<KyPslJcR6nfl3u<(8q3$2v!E;mJyHb$f1g%zX7AfG{FDRV~h5G%m+NUEPbd-"
        b"!#{P}^q%@3FeuD1#JAiMxw!2!*M==t9~3l!`{oVC{H(c~qxQY}{{RaNs(t",
    ),
}


# Coefficients only. No measured spectra, moments or eigensolver tolerances.
def trial(D):
    dims, data = PACK[D]
    d = dict(enumerate(dims))
    assert sum((2 * j + 1) * k for j, k in d.items()) == D
    a = np.frombuffer(zlib.decompress(base64.b85decode(data)), np.uint8).reshape(3, -1).astype(np.int64)
    v = a[0] + 256 * a[1] + 65536 * a[2]
    u = (v >> 1) ^ -(v & 1)
    b = {}
    pos = 0
    for i, m in d.items():
        for j, n in d.items():
            if i > j or not tri(i, j, 2):
                continue
            if i == j:
                y = np.zeros((m, m), np.int64)
                k = m * (m + 1) // 2
                y[np.triu_indices(m)] = u[pos : pos + k]
                y += np.triu(y, 1).T
            else:
                k = m * n
                y = u[pos : pos + k].reshape(m, n)
            pos += k
            b[i, j] = y
            b[j, i] = (-1) ** (i + j) * y.T
    assert pos == len(u)
    return Tensor(d, b, 19)


def energies():
    # The entries specify outgoing upper bounds on -x_n/n in millionths.
    angular_check(7)
    a = -ten() / 10 - K
    last = 10
    comparisons = 0
    for D, q, p, rows in [
        (
            111,
            0.014,
            0,
            [
                (12, 23200),
                (14, 16700),
                (16, 12570),
                (18, 9740),
                (20, 7750),
                (24, 5300),
                (28, 3880),
                (32, 2900),
                (36, 2280),
            ],
        ),
        (280, 0.39, 0.2, [(42, 1500), (48, 1060), (56, 710), (64, 510), (74, 363), (80, 310)]),
        (500, 0.646, 0.36, [(96, 136), (120, 66), (160, 31)]),
        (1357, 0.84, 0.52, [(240, F(28, 10)), (296, F(1000000, 15 * 296**2))]),
    ]:
        t = trial(D)
        assert max(t.d) <= 7
        result = measure(t, [n for n, _ in rows], q, p, limit=D == 1357)
        for n, amount in rows:
            z, y, u = result[n]
            b = F(amount, 1000000)
            assert last < n and a > b > 0

            def test(d):
                m = n * d
                return (u + y * I.point(2 * m - F(2, n)) + z * I.point(m * (m - F(2, n)))).r

            l, r = test(a), test(b)
            log(
                "N",
                n,
                "outgoing deficit",
                n * b,
                "sign margins x 10^12",
                (-l) * 10**12 // M,
                (-r) * 10**12 // M,
            )
            # Uniform spare margin for the two unnormalized polynomial tests.
            assert 10**8 * max(l, r) < -M
            comparisons += 2
            last, a = n, b
        links.cache_clear()
    assert last == 296 and a * last**2 == F(1, 15) and comparisons == 40
    log("Verified all 40 signs with margins above 1/10^8")


def inputs():
    """Recompute the three finite bounds consumed by SpinTwoRing.periodic_gap."""
    assert K == F(4761248216, 10**9)
    energies()
    H, q = heat()
    n = 296
    assert K >= F(476124, 100000)
    u = F(37, 1000)
    assert u - F(23, 4) * F(4691, 1000) * (1 / (1 - u * u / 2) - 1) > F(1849, 100000)
    r = eu(-F(1849 * n, 100000))
    s = eu(-u * n)
    assert 0 < r < 1 and 0 < s < 1
    cap = (H**n + q**n) * (1 + 2 * r / (1 - s)) / (1 - r)
    assert cap < 4800 and 4800 * 592 < 5000 * 569
    log("Thermal cap in millionths, rounded up:", -((-cap * 10**6) // 1))
    return {"K": str(K), "heat": {"n": n, "t": "23/4", "upper": "4800"},
            "lo296": "-1/4440", "hi4736": "0"}


def enclosure():
    started = time.perf_counter()
    cert = inputs()
    lower = tail(cert["heat"]["n"])
    assert 4 < K < F(16, 3)
    for j in range(5):
        a = j * (j + 1)
        b = abs(j - 2)
        assert F(a - 12, 2) + b * (b + 1) - a - 6 >= -16
    assert 6 < 32 * (K / (16 - 3 * K)) ** 2
    upper = F(587493286, 10**9)
    assert 4 * K / (6 + 2 * K**2 / (16 - 3 * K)) <= upper
    log("Checks completed in seconds", round(time.perf_counter() - started, 3))
    return lower, upper


if __name__ == "__main__":
    if sys.argv[1:] == ["--inputs-only"]:
        print(json.dumps(inputs(), sort_keys=True))
    elif len(sys.argv) == 1:
        print(json.dumps({"interval": list(map(str, enclosure()))}))
    else:
        raise SystemExit("usage: python -I run.py [--inputs-only]")
