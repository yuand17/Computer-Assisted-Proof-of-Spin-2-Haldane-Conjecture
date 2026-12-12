"""D988 from the full magnetic ladder, with both orientations of each orbit.

Only the prior signed-square ladder library and the tensor integers are
inputs. The column identities are independent of the solver proposals.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import product
from math import isqrt
from pathlib import Path
import json
import sys
import numpy as np

from balls import Ball, Channel, S, ceil_sqrt
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "workers/local"))
from magnetic import valid, adj, channel, js, loop, h  # noqa: E402

if not __debug__:
    raise RuntimeError("Enable assertions")
DIGEST = "a952ac19db2f40c2b0ed5a11bdb2317a8f8b6cbf5cb170d42828f478b4035a9a"
K = Q("4.76124821542906")
S90 = 1 << 90
contact = cache(loop)


def tensor():
    raw = (ROOT / "checks/b988.json").read_bytes()
    assert sha256(raw).hexdigest() == DIGEST
    data = json.loads(raw)
    d = {int(i): v for i,v in data["d"].items()}
    assert list(d) == list(range(10)) and all(1 <= m <= 30 for m in d.values())
    assert sum((2*i+1)*m for i,m in d.items()) == 988
    b = {}
    for i,j in product(d,repeat=2):
        if i > j or not valid(i,j,2):
            continue
        a = np.array(data["b"][f"{i}.{j}"],dtype=object)
        assert a.shape == (d[i],d[j])
        assert all(type(x) == int and abs(x) < (1<<49) for x in a.flat)
        if i == j:
            assert np.array_equal(a,a.T)
        b[i,j] = a
        b[j,i] = (-1)**(i+j) * a.T
    return d, b


def signed_root(x, scale):
    """x is the signed square of a real number."""
    v = isqrt(abs(x.numerator) * scale**2 // x.denominator)
    return -v if x < 0 else v


@cache
def coefficient(s,i,j,k,l,den):
    # The ordinary weight includes 1/sqrt((2i+1)(2j+1)).
    y = channel(s,i,j,k,l)
    assert y == (-1)**(i+j+k+l) * channel(s,k,l,i,j)
    assert y == (-1)**(i+j+k+l) * channel(s,j,i,l,k)
    return signed_root(y / Q(den), S90)


@cache
def contract(s,t):
    # Magnetic trace at the extremal state |s,s>.
    return Q(sum((2 if a == 0 else 1)*abs(h(t,s,a,s)) for a in (-1,0,1)),2)


def fold(s,e,labels):
    groups = defaultdict(list)
    for (i,j,a,b), index in labels.items():
        double = (i,a) != (j,b)
        groups[i,j,double].append((index,a,b))
    result = []
    for (i,j,double), rows in groups.items():
        pos, a, b = np.array(rows,dtype=np.int32).T
        orient = [(i,j,a,b,1)]
        if double:
            orient.append((j,i,b,a,e*(-1)**(i+j-s)))
        result.append((pos,orient))
    return result


def matrix(v, labels, b):
    s,e = v
    d = len(labels)
    blocks = fold(s,e,labels)
    output = np.zeros((d,d),np.int64)
    # The normalizing square roots and signs include BOTH parity orbits.
    for pos,(rows,rr) in enumerate(blocks):
        for cols,cc in blocks[:pos+1]:
            raw = np.zeros((len(rows),len(cols)),dtype=object)
            for i,j,a,y,sr in rr:
                for k,l,c,t,sc in cc:
                    if (i,k) not in b or (j,l) not in b:
                        continue
                    weight = sr*sc*coefficient(s,i,j,k,l,len(rr)*len(cc))
                    if not weight:
                        continue
                    raw += (weight*b[i,k][np.ix_(a,c)]) * b[j,l][np.ix_(y,t)]
            # 90 angular bits plus 96 leg bits, rounded to 62 bits.
            rounded = (raw+(1<<123)) >> 124
            assert np.max(abs(rounded)) <= S
            block = rounded.astype(np.int64)
            if rr is cc:
                assert np.array_equal(block,block.T)
            output[np.ix_(rows,cols)] = block
            output[np.ix_(cols,rows)] = block.T
    return Channel(output)


class Geometry:
    """Ordered multiplicity labels. L[v,u] acts from v to u."""

    def __init__(self):
        d, self.b = tensor()
        self.labels, self.diag, self.memo = {}, {}, {}
        for s,e in product(range(19),(-1,1)):
            v = s,e
            labels = {}
            diag = []
            for i,j in product(d,repeat=2):
                if i > j or not valid(i,j,s):
                    continue
                for a,b in product(range(d[i]),range(d[j])):
                    if (i,a) > (j,b) or ((i,a)==(j,b) and e!=(-1)**s):
                        continue
                    labels[i,j,a,b] = len(labels)
                    # The diagonal is (C_s-6 I)/2.
                    num = 2*i*(i+1) + 2*j*(j+1) - s*(s+1) - 24
                    diag.append(num << 53)  # 2**53 * 2**6 / 2**62 = 1/8
            if labels:
                self.labels[v] = labels
                self.diag[v] = Ball(np.array(diag,np.int64)[:,None],6)
        assert len(self.labels)==37
        assert sum((2*s+1)*len(a) for (s,e),a in self.labels.items()) == 988**2
        self.edge = {v: [] for v in self.labels}
        self.links = {}
        for v,u in product(self.labels,repeat=2):
            s,e = v
            t,z = u
            if z != -e or not adj(s,t):
                continue
            vals = []
            for key,col in self.labels[v].items():
                if key not in self.labels[u]:
                    continue
                i,j = key[:2]
                q = js(i,j,t,s)
                if not q:
                    continue
                assert q == js(i,j,s,t)
                val = signed_root(q, 1<<58)
                assert 0 < abs(val) <= S
                vals.append((self.labels[u][key], col, val))
            if vals:
                rows,cols,w = np.array(vals,dtype=np.int64).T
                assert len(set(rows)) == len(set(cols)) == len(w)
                self.edge[v].append(u)
                self.links[v,u] = (len(self.labels[u]), rows, cols,
                                   Ball(w,4,ceil_sqrt(len(w))*16))
        assert all((u,v) in self.links for v,u in self.links)

    def J(self,v,u,x):
        return x.scatter(*self.links[v,u])

    def T(self,v):
        if v not in self.memo:
            self.memo[v] = matrix(v,self.labels[v],self.b)
        return self.memo[v]

    def evict(self,spin):
        for key in list(self.memo):
            if key[0] < spin - 2:
                del self.memo[key]


def tiles(g, v, x, tx):
    """Return the centered bond applied to x and both contact diagonals.

    Both unshifted bond occurrences are computed with the total Casimir,
    using no eigenvalue identity. The mixed term uses the nine magnetic
    components summed directly in magnetic.loop.
    """
    t = g.T(v)
    s = v[0]
    tx2 = t(tx)
    c0 = x.scale(g.diag[v])
    bond = tx2.scale(g.diag[v]) + t(t(c0))
    z, tz = {}, {}
    correction = Ball(np.zeros_like(x.a))
    subtractions = Ball(np.zeros(x.a.shape[1],np.int64))
    for a in g.edge[v]:
        y = g.J(v,a,x)
        ta = g.T(a)
        ty = ta(y)
        ty2 = ta(ty)
        z[a] = g.J(v,a,tx) - ty
        tz[a] = ta(z[a])
        f = contract(s,a[0])
        bond = bond - g.J(a,v,ty2).scale(f)
        correction = correction + g.J(a,v,z[a]).scale(f)
        # y^T (Phi_h)_a y in the next spin sector a.
        m = y.scale(g.diag[a]).dot(ty2).scale(2)
        for u in g.edge[a]:
            p = g.T(u)(g.J(a,u,y))
            m = m - p.dot(p).scale(contract(a[0],u[0]))
        subtractions = subtractions + m.scale(f)
    second = c0.dot(bond).scale(2) - subtractions
    contact_half = -correction.dot(bond)
    for a in g.edge[v]:
        for u in g.edge[a]:
            p = g.J(a,u,tz[a]) - g.T(u)(g.J(a,u,z[a]))
            for l in g.edge[v]:
                if (l,u) in g.links:
                    coeff = contact(s,l[0],u[0],a[0],s)
                    if coeff:
                        contact_half = contact_half - g.J(l,u,z[l]).dot(p).scale(coeff)
    second = second + x.dot(bond).scale(2*K) + tx.dot(tx).scale(K*K)
    shared = contact_half.scale(2) + tx.dot(bond).scale(4*K) + tx.dot(tx2).scale(2*K*K)
    return bond + tx2.scale(K), second, shared
