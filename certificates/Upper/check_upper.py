"""Independent finite integer witness for x_2496. Use Python 3.11+ with assertions.
Only --make requires NumPy. Checking the witness uses the standard library.
Input is the public supplement .zip, or the underlying trial_further.json.
There are no imports of trial solvers, numerical measurements or root data.
"""
import argparse
import gzip
import hashlib
import json
import math
import time
import zipfile
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run Python without -O")

TARGET = Q("4.76124821542906")
TENSOR = "research/integer-spin/2026-12-10_yuand17_10de5579/workers/field26/energy/trial_further.json"
SHA = "e432b20167c44f83d088d93ac1e130a4b10c662466cfe6de411f443cfd873be4"
S = 99999999999990718 * 10**15
B = math.comb
w = [B(4, a) for a in range(5)]


def tensor(path):
    if path.suffix == ".zip":
        with zipfile.ZipFile(path) as z:
            raw = z.read(TENSOR)
    else:
        raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == SHA
    t = json.loads(raw)
    spins = t["virtual_spins"]
    assert spins == sorted(spins) and all(type(j) is int and j >= 0 for j in spins)
    dim = Counter(spins)
    assert sum(2*j+1 for j in spins) == 1573
    # Read successive multiplicity rows, with only admitted column spins.
    pars = iter(map(int, t["integer_parameters"]))
    mats = {(j, k): [] for j in dim for k in dim if abs(j-k) <= 2 <= j+k}
    for j in spins:
        for k in dim:
            if (j, k) in mats:
                mats[j, k].append([next(pars) for _ in range(dim[k])])
    assert next(pars, None) is None
    return dim, mats


def letters(j, k):
    """P[a,b] is the entry in column b and row b+a-2+j-k.
    Generate the top component by commuting with raising, then lower.
    The trial is defined by these tables even without any covariance claim.
    """
    p = {(4, 0): Q(1)}
    for b in range(2*k):
        r = b+2+j-k
        p[4, b+1] = p[4, b] * Q(2*j-r, 2*k-b)
    for a in range(4, 0, -1):
        for b in range(2*k+1):
            r = b+a-2+j-k
            p[a-1, b] = (r*p[a, b] - b*p.get((a, b-1), 0)) / a
    den = math.lcm(*(x.denominator for x in p.values()))
    q = {key: int(den*x) for key, x in p.items() if x}
    div = math.gcd(*q.values())
    assert div > 0 and all(0 <= b+a-2+j-k <= 2*j for a, b in q)
    return {i: x//div for i, x in q.items()}


def one_site(p, j, k):
    """Verify both contractions in the raw magnetic basis, including dimension factors."""
    right = [0] * (2*j+1)
    left = [Q(0)] * (2*k+1)
    for (a, b), x in p.items():
        r = b+a-2+j-k
        right[r] += w[a]*x*x*B(2*k, b)
        left[b] += Q(w[a]*x*x, B(2*j, r)*(2*j+1))
    c = right[0]
    assert c > 0 and all(x == c*B(2*j, r) for r, x in enumerate(right))
    assert all(x*B(2*k, b)*(2*k+1) == c for b, x in enumerate(left))
    return c


def bond_coeffs(p, j, l, mids):
    """Trace both magnetic ends. Apply 2 Sz Sz + S+ S- + S- S+ directly.
    Neighbouring binomial square roots cancel before multiplication.
    """
    m = len(mids)
    # Common denominator for the left trace and the factor 1/2.
    scale = 2*(2*j+1)*math.lcm(*(B(2*j, r) for r in range(2*j+1)))
    out = [[0]*m for _ in mids]
    norm = [[0]*m for _ in mids]
    for d in range(2*l+1):
        paths = {}
        for a, b in product(range(5), repeat=2):
            u = d+a+b-4+j-l
            v = [p[j, k].get((a, d+b-2+k-l), 0)*p[k, l].get((b, d), 0)
                 for k in mids]
            if any(v):
                assert 0 <= u <= 2*j
                paths[a,b] = v
        for (a,b), v in paths.items():
            u = d+a+b-4+j-l
            weight = (scale//(2*(2*j+1)*B(2*j, u))) * B(2*l,d)*w[a]*w[b]
            action = [2*(a-2)*(b-2)*x for x in v]
            for key, c in [((a+1,b-1), (4-a)*b), ((a-1,b+1), a*(4-b))]:
                if key in paths:
                    for t, val in enumerate(paths[key]):
                        action[t] += c*val
            for f, val in enumerate(v):
                if val:
                    for t in range(m):
                        out[f][t] += weight*val*action[t]
                        norm[f][t] += 2*weight*val*v[t]
    assert out == list(map(list, zip(*out)))
    assert all(x % scale == 0 for row in out for x in row)
    return [[x//scale for x in row] for row in out], norm, scale


def transpose(a):
    return list(map(list, zip(*a, strict=True)))


def mm(a, b):
    cols = transpose(b)
    assert len(a[0]) == len(b)
    return [[sum(x*y for x, y in zip(row, c, strict=True)) for c in cols] for row in a]


def pair(a,b):
    return sum(x*y for row,col in zip(a,b,strict=True) for x,y in zip(row,col,strict=True))


def channel(dims, m, c, X, adj):
    Y = {j: [[0]*d for _ in range(d)] for j,d in dims.items()}
    for key, a in m.items():
        j,k = key
        if adj:
            j,k,a = k,j,transpose(a)
        z = mm(mm(a, X[k]), transpose(a))
        for row, block in zip(Y[j], z, strict=True):
            for h, val in enumerate(block):
                row[h] += c[key]*val
    return Y


def positive(a):
    """Sylvester criterion. Bareiss pivots are the successive leading principal minors."""
    assert a == transpose(a) and a
    a = [row[:] for row in a]
    last = 1
    for i in range(len(a)):
        cur = a[i][i]
        assert cur > 0, ("nonpositive minor", i)
        for k in range(i+1, len(a)):
            for h in range(k, len(a)):
                q,r = divmod(cur*a[k][h] - a[i][k]*a[i][h], last)
                assert r == 0
                a[k][h] = q
        last = cur


def search(dims,m,c,steps):
    import numpy as np
    # Proposal only. Exact acceptance below works for arbitrary integer candidates.
    arrays = {i: np.array(a,dtype=object) for i,a in m.items()}
    L = {j: np.eye(d, dtype=object)*(1<<167) for j,d in dims.items()}
    R = {j: np.eye(d, dtype=object)*(1<<179) for j,d in dims.items()}
    for n in range(steps):
        newL = {j: np.zeros_like(x) for j,x in L.items()}
        newR = {j: np.zeros_like(x) for j,x in R.items()}
        for (j,k),a in arrays.items():
            newL[k] += (a.T @ L[j] @ a)*c[j,k]
            newR[j] += (a @ R[k] @ a.T)*c[j,k]
        for j in dims:
            L[j] = (newL[j] + S//2)//S
            R[j] = (newR[j] + S//2)//S
        if (n+1)%100 == 0 or n+1 == steps or n == 2:
            print("proposal", n+1, "time", round(time.monotonic()-START, 2), flush=True)
    return [{str(j): x.tolist() for j,x in Z.items()} for Z in (L,R)]


def verify(dims,m,p,c,witness):
    L,R = [{int(j): x for j,x in obj.items()} for obj in witness]
    for X in (L,R):
        assert set(X) == set(dims)
        for j, x in X.items():
            assert len(x) == dims[j] and all(len(row) == dims[j] for row in x)
            assert all(type(a) is int for row in x for a in row)
            positive(x)
    tr = channel(dims,m,c,R,False)
    tl = channel(dims,m,c,L,True)
    for X,Y in ((L,tl),(R,tr)):
        for j in dims:
            positive([[S*x-y for x,y in zip(row,col,strict=True)]
                      for row,col in zip(X[j],Y[j],strict=True)])
    overlap = sum(pair(L[j],R[j]) for j in dims)
    one = sum(pair(tl[j],R[j]) for j in dims)
    assert 0 < one == sum(pair(L[j],tr[j]) for j in dims) < S*overlap
    print("positive definite matrices",4*len(dims),"positive leading minors",4*sum(dims.values()))
    print("s",S,"pairing",overlap,"trace defect times s",S*overlap-one)
    print("one-site blocks",len(c),flush=True)
    energy = count = 0
    for j,l in product(dims,repeat=2):
        mids = [k for k in dims if (j,k) in m and (k,l) in m]
        if not mids:
            continue
        count += 1
        g,idn,scale = bond_coeffs(p,j,l,mids)
        # The identical two-site contraction with the identity is T^2.
        for i,k in enumerate(mids):
            for h,a in enumerate(mids):
                assert idn[i][h] == (scale*c[j,k]*c[k,l] if k == a else 0)
        words = [mm(m[j,k],m[k,l]) for k in mids]
        for u,row in zip(words,g,strict=True):
            v = mm(mm(L[j],u),R[l])
            for z,coef in zip(words,row,strict=True):
                energy += coef*pair(v,z)
    print("two-site blocks",count,"unscaled exchange numerator",energy)
    density = Q(energy,S*S*overlap)
    shift = density + TARGET
    print("rational upper bound per bond",density)
    print("upper bounds in units of 10^-21, rounded up")
    for name,value in [("density",density),("shifted",shift),("x2496",2496*shift)]:
        print(name, -((-value*10**21)//1))
    assert shift < -Q(1,10**14)
    print("PASS x_2496 < -2496/10^14 by the stationary completion and density monotonicity.")


def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("input",type=Path)
    a.add_argument("witness",type=Path)
    a.add_argument("--make",type=int,metavar="N",help="propose with N steps, store only on success")
    a.add_argument("--pilot",action="store_true")
    args = a.parse_args()
    dims, m = tensor(args.input)
    p = {key: letters(*key) for key in m}
    c = {key: one_site(p[key],*key) for key in m}
    print("input SHA256",SHA,"D",sum((2*j+1)*d for j,d in dims.items()),flush=True)
    if args.pilot:
        search(dims,m,c,3)
        print("pilot only")
        return
    if args.make:
        witness = search(dims,m,c,args.make)
    else:
        witness = json.loads(gzip.decompress(args.witness.read_bytes()))
    verify(dims,m,p,c,witness)
    if args.make:
        with args.witness.open("xb") as f:
            f.write(gzip.compress(json.dumps(witness,separators=(",",":")).encode(), mtime=0))
    print("witness SHA256", hashlib.sha256(args.witness.read_bytes()).hexdigest())
    print("seconds",round(time.monotonic()-START,3))


if __name__ == "__main__":
    START = time.monotonic()
    main()

