"""SU(2) reduced transfers from physical matrix elements.
No importing of the numerical supplement. The sole data for the letters
are the MPS coefficients and, at D=1573, a choice of virtual gauge.
"""
import hashlib
import json
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb as binom, factorial, isqrt
from pathlib import Path
import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O")
F = 110
U = 1 << F
P = 248
A = 1 << P
K = Q("4.76124821542906")
OLD = Q("4.76124819623059")
ROOT = "2026-12-12_yuand17_2236626c"
TRIAL = "2026-12-10_yuand17_10de5579/workers/field26/energy/trial_further.json"


def read(path, sha=None):
    raw = Path(path).read_bytes()
    if sha:
        assert hashlib.sha256(raw).hexdigest() == sha
    return json.loads(raw)


def valid(j,k,r):
    return abs(j-k) <= r <= j+k


def floor_root(x, bits=P):
    x = Q(x)
    return isqrt((x.numerator << (2*bits))//x.denominator)


@cache
def Y(i,j,k):
    """Signed squares of the entries of unit Hilbert--Schmidt tensors.
    Use a binomial monomial basis first. No irrational arithmetic.
    Key is (magnetic number of the tensor, magnetic column index).
    """
    assert valid(i,j,k)
    p = {(k,-j):Q(1)}
    for m in range(-j,j):
        p[k,m+1] = p[k,m] * Q(i-m-k,j-m)
    for q in range(k,-k,-1):
        for m in range(-j,j+1):
            p[q-1,m] = ((i+m+q)*p[q,m]-(j+m)*p.get((q,m-1),0))/(k+q)
    a = {}
    for (q,m),v in p.items():
        if v:
            assert abs(m+q) <= i
            a[q,m] = v*abs(v)*Q(binom(2*k,k+q)*binom(2*j,j+m),binom(2*i,i+m+q))
    totals = [sum(abs(a.get((q,m),0)) for m in range(-j,j+1)) for q in range(-k,k+1)]
    assert min(totals) == max(totals) > 0
    return {key:v/totals[0] for key,v in a.items()}


def signed(x):
    return floor_root(x) if x >= 0 else -floor_root(-x)


@cache
def symbol(i,j,k):
    return {key:signed(x) for key,x in Y(i,j,k).items()}


@cache
def ratio(t,s,r):
    # The reference value uses m=s, q=t-s. We never divide rounded entries.
    d = Y(t,s,r)
    ref = d[t-s,s]
    assert abs(ref) >= Q(1,10**8)
    return {key:signed(v/ref) for key,v in d.items()}


def allowed(j,k):
    return range(abs(j-k), j+k+1)


@cache
def labels(ds,s):
    loc = {}
    n = 0
    for i,d in enumerate(ds):
        for j,e in enumerate(ds):
            if valid(i,j,s):
                loc[i,j] = n
                n += d*e
    assert n <= sum(ds)**2 <= 221**2
    return loc,n


@cache
def fold(ds,s,e):
    """For every parity coordinate give its one or two positions in the ordered space."""
    loc,n = labels(ds,s)
    I,J,Z = [],[],[]
    for (i,j),off in loc.items():
        if i > j:
            continue
        for a,b in product(range(ds[i]),range(ds[j])):
            if (i,a) > (j,b) or ((i,a) == (j,b) and e != (-1)**s):
                continue
            I.append(off+a*ds[j]+b)
            J.append(loc[j,i]+b*ds[i]+a)
            Z.append(0 if I[-1] == J[-1] else e*(-1)**(i+j-s))
    assert len(set(I+J)) == len(I)+sum(z!=0 for z in Z)
    return tuple(np.asarray(t,np.int32) for t in (I,J,Z))


def read_long(base):
    d = read(base/TRIAL,"e432b20167c44f83d088d93ac1e130a4b10c662466cfe6de411f443cfd873be4")
    g = read(base/ROOT/"workers/energy/frozen_gauge.json",
             "0627a419935588d887bd87e810b67f45f3957be07f0fd4926d852152a2454426")
    ds = tuple(Counter(d["virtual_spins"])[j] for j in range(11))
    assert d["virtual_spins"] == [j for j,m in enumerate(ds) for _ in range(m)]
    A0 = {j:np.array(g["G"][str(j)],object) for j in range(11)}
    D0 = {j:np.array(g["H"][str(j)],object) for j in range(11)}
    # Choose a trial directly, by 2 integer improvements and a floor. No
    # theorem in this file needs the approximate inverse to be accurate.
    den = 1 << 120
    for _ in range(2):
        for j,dj in enumerate(ds):
            D0[j] = D0[j] @ ((2*den*(1<<120))*np.eye(dj,dtype=object)-A0[j]@D0[j])
        den = den*den*(1<<120)
    den = den*(1<<120)*10**16
    pars = iter(map(int,d["integer_parameters"]))
    w = {}
    for i,m in enumerate(ds):
        nb = [j for j in range(len(ds)) if valid(i,j,2)]
        n = sum(ds[j] for j in nb)
        rows = np.array([[next(pars) for _ in range(n)] for _ in range(m)],object)
        h = 0
        for j in nb:
            # Primitive magnetic table, highest component positive.
            from check_upper import letters,one_site
            c = one_site(letters(i,j),i,j)
            t = A0[i] @ rows[:,h:h+ds[j]] @ D0[j]
            h += ds[j]
            def choose(x):
                assert type(x) is int
                return (1 if x>=0 else -1)*isqrt((x*x*c << 256)//(den*den))
            w[i,j] = np.vectorize(choose,otypes=[object])(t)
    assert next(pars,None) is None
    raw = json.dumps({str(k):x.tolist() for k,x in w.items()},sort_keys=True,separators=(",",":"))
    assert hashlib.sha256(raw.encode("ascii")).hexdigest() == "fd3911258c368e761263cfd929bdee9ee79d534495321c91e4ced1749e307945"
    return ds,w,128


def read_small(base,dim):
    name,sha = {
        988:("b988","a952ac19db2f40c2b0ed5a11bdb2317a8f8b6cbf5cb170d42828f478b4035a9a"),
        111:("p111_36","b3f692ac5acf3d5f166ab1f944e1dd66daff2c23f84f9aa4c46ae0ce1014dbc1")
    }[dim]
    t = read(base/ROOT/f"checks/{name}.json",sha)
    ds = tuple(t["d"][str(i)] for i in range(len(t["d"])))
    w = {}
    for i,j in product(range(len(ds)),repeat=2):
        if i<=j and valid(i,j,2):
            block = np.array(t["b"][f"{i}.{j}"],object)
            assert i!=j or np.array_equal(block,block.T)
            w[i,j],w[j,i] = block,(-1)**(i+j)*block.T
    return ds,w,48


@cache
def angle_factor(large,i,j):
    return floor_root(Q((2*i+1)*(2*j+1) if large else 1,25))


@cache
def angular(large, s,t,r, i,j,l,h):
    """Project using the input and output highest tensors and the full sum over m.
    D^0=I, D^r=Y_(2,2)^r for r>0. 248-bit roots, one shift at end.
    """
    q = t-s
    a,b,c,d = symbol(i,j,t),symbol(l,h,s),symbol(i,l,2),symbol(j,h,2)
    Yp = symbol(2,2,r)
    total = 0
    for m in range(-h,l-s+1):
        y = b[s,m]
        for z in range(max(-2,-2-q),min(2,2-q)+1):
            total += (a.get((t,m+z),0)*y*c.get((z+q,m+s),0)*
                      d.get((z,m),0)*(Yp.get((q,z),0) if r else A))
    v = total*angle_factor(large,i,j)
    # Exact magnitude of the sum is bounded a priori by 105*5.
    # The retained coefficient is within 2 ulp of its true value.
    value = v >> (6*P-F)
    assert abs(value) <= 8*U
    return value


def plan(ds,large,s,t,r):
    so,n = labels(ds,s)
    to,m = labels(ds,t)
    assert valid(t,s,r) and r <= 4
    key = []
    a = []
    for i,j in to:
        for l,h in so:
            if valid(i,l,2) and valid(j,h,2):
                f = angular(large,s,t,r,i,j,l,h)
                # Retain all coefficients, including zeros. A zero after rounding may be nonzero.
                key.append([i,j,l,h,to[i,j],so[l,h]])
                a.append(f)
    return np.array(key,dtype=np.int32),a


# Independent local insertions. The selected letters (0,+1,-1) are
# Sz,S+,S-. Code 2 denotes the identity.
@cache
def local(word):
    # Produce the expansion in D^r. Work on the unnormalized binomial
    # basis, so the non-square-root part is always integral.
    q = sum(a for a in word if a != 2)
    if abs(q) > 4:
        return ()
    u = []
    for m in range(-2,3):
        x = 1
        z = m
        for a in reversed(word):
            if a==2:
                continue
            x *= z if a==0 else 2-z*a
            z += a
        if x:
            assert abs(z)<=2 and z-m==q
            u.append((m,x,Q(binom(4,m+2),binom(4,z+2))))
    out = []
    for r in range(abs(q),min(4,len(word))+1):
        if r==0:
            val = sum(x for _,x,_ in u)*A//5
        else:
            val = sum(x*signed(Y(2,2,r).get((q,m),0)*rat) for m,x,rat in u)
        if abs(val) > (1<<44):
            out.append((r,q,val))
    return tuple(out)


@cache
def physical(large,ell,k):
    """Expand every ordered product visiting all bonds. No approximated MPO table."""
    kap = OLD if large else K
    assert 1 <= ell <= k <= 4
    acc = defaultdict(int)
    for word in product(range(ell),repeat=k):
        if len(set(word))!=ell:
            continue
        for terms in product((0,1,-1,2),repeat=k):
            sites=[[] for _ in range(ell+1)]
            v=Q(1,factorial(k))
            for pos,op in zip(word,terms):
                if op==2:
                    v *= kap
                    continue
                sites[pos].append(op)
                sites[pos+1].append(-op)
                if op:
                    v /= 2
            f = (v.numerator*A)//v.denominator
            for row in product(*(local(tuple(x)) for x in sites)):
                ranks = tuple(z[0] for z in row)
                qs = tuple(z[1] for z in row)
                y = f
                for _,_,x in row:
                    y *= x
                acc[ranks,qs] += y
    out = defaultdict(list)
    for (ranks,qs),y in acc.items():
        assert sum(qs)==0
        y >>= P*(ell+1)
        if abs(y) > 1<<80:
            out[ranks].append((qs,y))
    return dict(out)


@cache
def recipes(large,s,ell,k):
    # Each word of transitions below is listed from the left to the right
    # of the matrix product. The argument to each map is on its right.
    final = []
    for ranks,values in physical(large,ell,k).items():
        def walk(path):
            if len(path)==ell+1:
                if valid(path[-1],s,ranks[-1]):
                    yield path+(s,)
            else:
                for j in allowed(path[-1],ranks[len(path)-1]):
                    yield from walk(path+(j,))
        for path in walk((s,)):
            h = 0
            for qs,y in values:
                m = s
                for i in range(ell,-1,-1):
                    t,u = path[i],path[i+1]
                    y *= ratio(t,u,ranks[i]).get((qs[i],m),0)
                    if not y:
                        break
                    m += qs[i]
                h += y
            num = h >> (P*(ell+2)-F)
            if abs(num) > 1:
                trans = tuple(zip(path,path[1:],ranks))
                final.append((trans,num))
    return tuple(final)

