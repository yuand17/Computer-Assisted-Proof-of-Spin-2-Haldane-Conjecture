"""Rigorous absolute-error budget for Transfer/reduced.py and engine.py.

This script does not import the target. It covers an explicit superset of
all paths, so deletion of small terms or exact cancellations cannot bias it.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import product
from math import comb, factorial, prod, isqrt, ceil
from pathlib import Path
from time import monotonic

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
A,U=1<<248,1<<110
KCAP=Q(1011,1000)
REF={}
MAXRATIO={}

@cache
def symbols(i,j,r):
    """Unnormalised rank-r matrix tensor in the binomial basis.
    The formula includes the raising sign convention at highest weight.
    """
    assert abs(i-j)<=r<=i+j
    p={(r,q):Q(comb(i+j-r,j+q),comb(2*j,j+q)) for q in range(-j,i-r+1)}
    for a in range(r,-r,-1):
        for q in range(-j,j+1):
            v=Q((i+q+a)*p.get((a,q),0)-(j+q)*p.get((a,q-1),0),r+a)
            if v:
                assert abs(q+a-1)<=i
                p[a-1,q]=v
    for (a,q),v in p.items():
        assert v and abs(q+a)<=i
    return p

def local_support():
    """Check all omitted large ranks in one-site word expansions exactly."""
    count=zero=0
    for d in range(5):
        for w in product((-1,0,1),repeat=d):
            count+=1
            q=sum(w)
            raw={}
            for m in range(-2,3):
                z=m
                c=1
                for a in reversed(w):
                    c*=z if a==0 else 2-z*a
                    z+=a
                if c:
                    assert z==m+q and abs(z)<=2 and abs(c)<=4**d
                    raw[m]=c
            for r in range(d+1,5):
                y=symbols(2,2,r)
                value=sum(x*y.get((q,m),0)*Q(comb(4,2+m),comb(4,2+m+q)) for m,x in raw.items())
                assert value==0
                zero+=1
    print("one-site words",count,"exact large-rank cancellations",zero)

@cache
def ratio_majorant(t,s,r):
    """Ceil of the largest absolute CG component / reference component.
    Compute each normalized signed square's magnitude as a rational.
    """
    p=symbols(t,s,r)
    norm=defaultdict(int)
    squares={}
    for (a,m),v in p.items():
        z=v*v*Q(comb(2*s,s+m),comb(2*t,t+a+m))
        squares[a,m]=z
        norm[a]+=z
    assert len(norm)==2*r+1 and min(norm.values())>0
    assert len({c*comb(2*r,r+a) for a,c in norm.items()})==1
    ref=squares[t-s,s]/norm[t-s]
    assert ref>=Q(1,10**8)
    actual=max(x/norm[a]/ref for (a,m),x in squares.items())
    assert actual>=1
    m=isqrt(actual.numerator//actual.denominator)
    if m*m<actual: m+=1
    assert (m-1)**2<actual<=m*m
    REF[t,s,r]=ref
    MAXRATIO[t,s,r]=actual
    return m

@cache
def error_envelope(ell,k):
    """Bound a single (ranks,magnetic differences) physical coefficient.
    Count multiplicities exactly for each diagonal-shift pattern, bounding
    all shift coefficients by five, and other bond prefactors by one.
    """
    coverage=set()
    n=ell+1
    total_count=0
    # Bounds for all on-site coefficients, including their numerical values.
    norms=[1]+[isqrt(5*6**d)+2 for d in range(1,5)]
    initial_err=[0]+[(1<<44)+5*4**d for d in range(1,5)]
    error=amplitude=Q(0)
    for cnt in product(range(1,k+1),repeat=ell):
        if sum(cnt)!=k: continue
        orderings=factorial(k)//prod(factorial(x) for x in cnt)
        widths=(0,)+cnt+(0,)
        # Superset includes nonzero ranks even for the identity choices.
        coverage.update(product(*(range(x+y+1) for x,y in zip(widths,widths[1:]))))
        for shifts in product(*(range(c+1) for c in cnt)):
            h=sum(shifts)
            howmany=orderings*3**(k-h)*prod(comb(c,t) for c,t in zip(cnt,shifts))
            total_count+=howmany
            occupied=(0,)+tuple(x-y for x,y in zip(cnt,shifts))+(0,)
            ds=[x+y for x,y in zip(occupied,occupied[1:])]
            assert sum(ds)==2*(k-h) and len(ds)==n
            size=prod(norms[d] for d in ds)
            coeff=Q(5**h,factorial(k))
            amplitude+=howmany*coeff*size
            # First approximate the sites using exact prefactor, then floor
            # the prefactor once. Errors are measured in units of 1/A.
            propagation=sum(initial_err[d]*(size//norms[d]) for d in ds)
            error+=howmany*(size+coeff*propagation)
    onto=sum((-1)**(ell-j)*comb(ell,j)*j**k for j in range(ell+1))
    assert total_count==onto*4**k
    error+=(1<<80)+1
    approx=amplitude+error/A
    return tuple(sorted(coverage)),ceil(error),ceil(approx)

@cache
def charge_count(ranks):
    # Number of q vectors with sum zero. Invalid intermediate weights can
    # only decrease the number of nonzero contributions.
    c={0:1}
    for r in ranks:
        v=defaultdict(int)
        for k,w in c.items():
            for j in range(-r,r+1):
                v[k+j]+=w
        c=v
    return c[0]

def paths(s,ranks):
    """All closed triangle-rule paths, including paths with zero scalars."""
    def walk(i,path):
        j=path[-1]
        if i==len(ranks):
            if j==s: yield path
            return
        r=ranks[i]
        available=sum(ranks[i+1:])
        for u in range(abs(j-r),j+r+1):
            if abs(s-u)<=available:
                yield from walk(i+1,path+(u,))
    return walk(0,(s,))

def cost(s,ell,k):
    n=ell+1
    candidates,err,amp=error_envelope(ell,k)
    count=weight=0
    for ranks in candidates:
        for p in paths(s,ranks):
            ratios=prod(ratio_majorant(t,u,r) for t,u,r in zip(p,p[1:],ranks))
            count+=1
            weight+=charge_count(ranks)*ratios
    # The 2/U term allows for the floor at the end of a path as well as
    # omission of a coefficient of 0 or ±1 on that grid. Norm for the
    # product of n compressed one-site maps is <=1.011^n.
    first=Q(weight*(err+n*amp)*U,A)
    final=(first+2*count)*KCAP**n
    assert final<1<<23
    return len(candidates),count,weight,err,amp,first,final

def fixed_kernel():
    # Accuracy of angular() before the shift to 110 bits.
    assert (5*105*5+105)*U<A
    # For M=max|x|, each bound below is a multiplier of (1+M)/U.
    eP=43
    eQ=5*(8*eP+2*86+1)
    eZ=5*43*(2*eQ+5*9*86+1)
    assert eZ<=5*10**6
    # Deflated dense matrix error, before the last nearest rounding.
    e2=2*(8*(2+2+1)+2*4+1)
    e3=2*e2+72+1
    assert Q(e3,U)<Q(1,2**51)
    # Each fixed center norm uses fewer than 2^27 terms <=2^96.
    assert 2**27*2**96<2**128
    print("one-site apply error multiplier",eZ,"dense angular error multiplier",e3)

if __name__=="__main__":
    clock=monotonic()
    target=Path(__file__).resolve().parent.parent/"Transfer"/"reduced.py"
    if target.exists():
        print("reduced.py SHA-256",sha256(target.read_bytes()).hexdigest())
    local_support()
    fixed_kernel()
    print("D  s ell k  rank_vectors  paths  sum(q_count*ratio_product)"
          "  physical_error_ULP248  amplitude  ceil(pre_floor_ULP110) ceil(total_ULP110)")
    grand=0
    for dim,top,degree in ((988,7,2),(1573,3,4)):
        rows=[]
        for k in range(1,degree+1):
            for ell in range(1,k+1):
                for s in range(top+1):
                    z=cost(s,ell,k)
                    grand+=z[1]
                    print(dim,s,ell,k,*z[:5],ceil(z[-2]),ceil(z[-1]))
                    rows.append((z[-1],(s,ell,k)))
        v,tag=max(rows)
        print("worst",dim,tag,"ceil(total_ULP110)",ceil(v))
    print("reference square minimum",min(REF.values()),
          "maximum squared ratio",max(MAXRATIO.values()),"transition triples",len(REF))
    print("PASS total paths inspected",grand,"budget",1<<23,"seconds",round(monotonic()-clock,3))
