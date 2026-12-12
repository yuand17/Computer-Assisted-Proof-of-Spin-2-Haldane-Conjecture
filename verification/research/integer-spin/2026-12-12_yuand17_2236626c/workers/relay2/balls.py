"""Independent dyadic Frobenius balls for the intermediate tensor.

A center A represents 2**e A / S, and r bounds the error times S.
The signed radix convolution evaluates both operands at 0, 1, -1, 2 and
infinity. No floating-point products occur in the acceptance path.
"""
from fractions import Fraction as Q
from math import isqrt
import numpy as np

if not __debug__:
    raise RuntimeError("Enable assertions")

S = 1 << 62
BASE = 1 << 21
MAX = 7500


def exact_dot(a, b):
    """(m,k) int32 times (k,n) int32 to (m,n) int64, exact, no saturation.

    May be replaced by a compatible compiled kernel. The callers have
    already proved that the sum of absolute products is below 2**59.
    """
    assert a.ndim == b.ndim == 2 and a.shape[1] == b.shape[0] <= MAX
    assert a.dtype == b.dtype == np.int32
    return a.astype(np.int64) @ b.astype(np.int64)


def ceil_sqrt(n):
    return 1 + isqrt(n-1) if n else 0


def cap(a):
    return max(-int(a.min(initial=0)), int(a.max(initial=0)))


def norm(a):
    """Upper integer square root after upward rounding in absolute value."""
    assert a.dtype == np.int64 and a.ndim <= 2 and a.size <= MAX**2
    if not a.size:
        return 0
    # Each tile has at most 2**20 entries of magnitude at most 2**21.
    total = 0
    for start in range(0, len(a), 128):
        tile = a[start:start+128]
        assert tile.size <= 2**20
        h = cap(tile)
        assert h < 1 << 63
        scale = max(0, h.bit_length()-21)
        t = 1 + ((np.abs(tile)-1) >> scale)
        total += int((t*t).sum()) << (2*scale)
    return ceil_sqrt(total)


def limbs(x):
    assert x.dtype == np.int64 and cap(x) <= S
    carry = (x + BASE//2) >> 21
    top = (carry + BASE//2) >> 21
    return tuple(np.ascontiguousarray(t, dtype=np.int32) for t in
                 (x-BASE*carry, carry-BASE*top, top))


def evaluate(parts):
    a, b, c = parts
    # All evaluations have magnitude <= 7 * (2**20+1).
    return (a, a+b+c, a-b+c, a+2*b+4*c, c)


def interpolate(values, scale):
    """Return floor((sum q_i BASE**i)/(S * 2**scale))."""
    q0, pos, neg, two, q4 = values
    assert all(v.dtype == np.int64 for v in values)
    assert np.all((pos-neg) % 2 == 0)
    odd = (pos-neg) >> 1
    q2 = ((pos+neg) >> 1) - q0 - q4
    v = two-q0-4*q2-16*q4-2*odd
    assert np.all(v % 6 == 0)
    q3 = v // 6
    q1 = odd-q3
    # The displayed shifts are arithmetic right shifts, also for negatives.
    assert 0 <= scale <= 14 and cap(q4) < (1 << (40+scale))
    tail = q2 + ((q1 + (q0 >> 21)) >> 21)
    return (q4 << (22-scale)) + ((2*q3 + (tail >> 20)) >> scale)


def kernel(x, y, mode):
    """Central products, accumulated at one common dyadic scale."""
    assert MAX * (7*(2**20+1))**2 < 2**59
    if mode == "mat":
        assert x.ndim == y.ndim == 2 and x.shape[1] == y.shape[0] <= MAX
        assert 0 < len(x) <= MAX and 0 < y.shape[1] <= MAX
        right = evaluate(limbs(y))
        # Only multiply thin rectangles here. Cholesky has its own kernel.
        assert y.shape[1] <= 300
        coeff = [np.empty((len(x), y.shape[1]), dtype=np.int64) for _ in range(5)]
        for lo in range(0, len(x), 256):
            rows = slice(lo,lo+256)
            for value, a, b in zip(coeff, evaluate(limbs(x[rows])), right):
                value[rows] = exact_dot(a, b)
    else:
        pairs = zip(evaluate(limbs(x)), evaluate(limbs(y)))
        if mode == "diag":
            assert x.shape == y.shape and x.ndim == 2 and len(x) <= MAX
            coeff = [np.einsum("ij,ij->j", a, b, dtype=np.int64) for a,b in pairs]
        else:
            assert mode == "scale"
            assert y.shape == (1,) or (x.ndim == 2 and y.shape == (len(x),1))
            coeff = [a.astype(np.int64)*b for a,b in pairs]
    scale = max(0, cap(coeff[-1]).bit_length()-40)
    return interpolate(coeff, scale), scale


def ceildiv(x):
    return (x + S - 1) // S


class Ball:
    """A real vector or thin rectangle, with one Frobenius radius."""

    def __init__(self, a, e=0, r=0):
        assert a.dtype == np.int64 and 1 <= a.ndim <= 2
        assert type(e) is int and type(r) is int and min(e, r) >= 0
        h = cap(a)
        assert h < 1 << 63
        if h > S:
            a, e = a >> 1, e+1
            r += ceil_sqrt(a.size) << e
            h = (h+1)//2
        if h and h < S//2 and e:
            bits = min(e, 62-h.bit_length())
            a, e = a << bits, e-bits
        assert cap(a) <= S and 0 <= e <= 60
        self.a, self.e, self.r = a, e, r
        self._norm = None

    @property
    def n(self):
        if self._norm is None:
            self._norm = norm(self.a) << self.e
        return self._norm

    @property
    def T(self):
        return Ball(self.a.T, self.e, self.r)

    def take(self, k):
        return Ball(self.a[..., :k], self.e, self.r)

    def integers(self):
        return (self.a.astype(object) * (1 << self.e)).tolist()

    def __neg__(self):
        return Ball(-self.a, self.e, self.r)

    def __sub__(self, y):
        return self + (-y)

    def __add__(self, y):
        assert self.a.shape == y.a.shape
        e = max(self.e, y.e)
        # Include one unit for each floor before the int64 addition.
        if ((cap(self.a) >> (e-self.e))+(cap(y.a) >> (e-y.e))+2 >= (1<<63)):
            e += 1
        a = (self.a >> (e-self.e)) + (y.a >> (e-y.e))
        fee = ((int(e > self.e) + int(e > y.e))*ceil_sqrt(a.size)) << e
        return Ball(a, e, self.r+y.r+fee)

    def multiply(self, y, mode, bound=None):
        a, scale = kernel(self.a, y.a, mode)
        e = scale + self.e + y.e
        # A supplied bound is for the left center, multiplied by S.
        xnorm = (self.n if bound is None else bound) if y.r else 0
        if mode == "scale":
            ynorm = cap(y.a) << y.e
        else:
            ynorm = y.n if self.r else 0
        r = ceildiv(self.r*ynorm + y.r*xnorm + self.r*y.r)
        return Ball(a, e, r+(ceil_sqrt(a.size) << e))

    def dot(self, y):
        return self.multiply(y, "diag")

    def mul(self, y, bound=None):
        return self.multiply(y, "mat", bound)

    def scale(self, factor):
        if isinstance(factor, Ball):
            return self.multiply(factor, "scale")
        q = Q(factor)
        e = 0
        while abs(q) > (1 << e):
            e += 1
        real = q * (S >> e)
        fee = (1 << e) if real.denominator != 1 else 0
        return self.multiply(Ball(np.array([int(real)],np.int64), e, fee), "scale")

    def scatter(self, size, rows, cols, weights):
        # The geometry builder checks that both index lists are injective.
        assert len(rows) == len(cols) and weights.a.shape == (len(rows),)
        row_weights = Ball(weights.a[:,None], weights.e, weights.r)
        x = Ball(self.a[cols], self.e, self.r).scale(row_weights)
        z = np.zeros((size, self.a.shape[1]), np.int64)
        z[rows] = x.a
        return Ball(z, x.e, x.r)


class Channel:
    """One uninserted, symmetric matrix with entry radius at most 1/S."""

    def __init__(self, a):
        assert a.ndim == 2 and a.dtype == np.int64 and cap(a) <= S
        assert a.shape[0] == a.shape[1] <= MAX
        for k in range(0, len(a), 128):
            assert np.array_equal(a[k:k+128], a[:, k:k+128].T)
        self.a = a

    def __call__(self, x, bound=None):
        a, scale = kernel(self.a, x.a, "mat")
        e = scale+x.e
        # For the residual test x is exact. Only after that test do we
        # need the global consequence ||T|| <= 1.001 for inexact x.
        nx = x.n if bound is None else bound
        r = ceildiv(len(self.a)*nx) + (1001*x.r+999)//1000
        return Ball(a, e, r+(ceil_sqrt(a.size) << e))
