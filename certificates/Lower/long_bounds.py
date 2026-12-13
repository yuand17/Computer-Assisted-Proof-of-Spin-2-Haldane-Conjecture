"""Outward integer intervals for the long-ring scalar part.

Independent of the repository's recheck/measurement programs.  Inputs are
the columns' centers and the measured operator, residual and pairing bounds.
"""
from fractions import Fraction as Q
from math import isqrt,factorial,comb
from itertools import product

if not __debug__:
    raise RuntimeError("Assertions required")
D=10**76
K=Q("4.76124821542906")
OLD=Q("4.76124819623059")
T=Q("1.011")
TAU=Q("1e-23")
assert T**5 * Q(1,2**81)<TAU
CP=Q(".845")
EPS=Q("1.03e-8")
CROSS=Q(".0093")
KOND=Q("1.052")
R0={f"{s}:{p}":Q(r,10**5) for s,rr in enumerate(
    ((85596,85064),(84992,85137),(85850,84961),(85449,85750)))
    for p,r in zip((-1,1),rr)}

def down(q):
    return Q(q*D//1,D)
def up(q):
    return -down(-q)
def sqrt_up(q):
    assert q>=0
    return Q(isqrt((q*D**2)//1)+1,D)
def string(x,lower=False,d=34):
    z=x*10**d//1 if lower else -((-x*10**d)//1)
    a,b=divmod(abs(z),10**d)
    return ("-" if z<0 else "")+f"{a}.{b:0{d}d}"

class I:
    """Closed intervals with endpoints represented by integers / 10^76."""
    __slots__=("l","u")
    def __init__(self,l,u):
        assert type(l)==int and type(u)==int and l<=u
        self.l,self.u=l,u
    def __neg__(self):
        return I(-self.u,-self.l)
    def __add__(self,other):
        b=interval(other)
        return I(self.l+b.l,self.u+b.u)
    __radd__=__add__
    def __sub__(self,other):
        return self + -interval(other)
    def __rsub__(self,other):
        return -self + other
    def __mul__(self,other):
        b=interval(other)
        p=(self.l*b.l,self.l*b.u,self.u*b.l,self.u*b.u)
        return I(min(p)//D,-((-max(p))//D))
    __rmul__=__mul__
    def __truediv__(self,other):
        b=interval(other)
        assert b.l*b.u>0
        return self*I(D**2//b.u,-(-D**2//b.l))
    def __abs__(self):
        return Q(max(-self.l,self.u),D)
    def ends(self):
        return Q(self.l,D),Q(self.u,D)
    def report(self,d=36):
        lo,hi=self.ends()
        return [string(lo,True,d),string(hi,False,d)]

def interval(x,e=0):
    if isinstance(x,I):
        assert e==0
        return x
    assert e>=0 and isinstance(x,(int,Q)) and isinstance(e,(int,Q))
    return I((x-e)*D//1,-(((-x-e)*D)//1))

def convolve(a,b,m):
    out=[0]*(m+1)
    for i,p in enumerate(a):
        for j,q in enumerate(b[:m+1-i]):
            out[i+j]+=p*q
    return out

def polynomial_power(z,n):
    # Positive integer powers by binary squaring, truncated after each product.
    assert n>0
    m=len(z)-1
    p=[interval(1)]
    while n:
        if n&1:
            p=convolve(p,z,m)
        n//=2
        if n:
            z=convolve(z,z,m)
    return p

def reciprocals(p):
    # Invert by formal convolution, then reuse the same series for 1/p^ell.
    m=len(p)-1
    z=[interval(1)/p[0]]
    for k in range(1,m+1):
        z.append(-sum(p[i]*z[k-i] for i in range(1,k+1))/p[0])
    powers=[None,z]
    for _ in range(2,m+1):
        powers.append(convolve(powers[-1],z,m))
    return powers

def insertion_caps(tight):
    # Onto counts by inclusion-exclusion.
    bond=4+OLD if tight else 9
    caps={(1,1):Q("1.041")}
    for k in (2,3,4):
        for ell in range(1,k+1):
            count=sum((-1)**(ell-j)*comb(ell,j)*j**k for j in range(ell+1))
            assert count>0
            caps[ell,k]=Q("4.201")*T**(ell-1)*bond**(k-2)*count/factorial(k)
    return caps

def field_dims():
    d=[20,36,43,40,31,22,14,8,4,2,1]
    assert sum((2*s+1)*b for s,b in enumerate(d))==1573
    for s in range(21):
        size=sum(u*v for i,u in enumerate(d) for j,v in enumerate(d) if abs(i-j)<=s<=i+j)
        diagonal=sum(u for i,u in enumerate(d) if 2*i>=s)
        for p in (-1,1):
            n,r=divmod(size+p*(-1)**s*diagonal,2)
            assert not r and n>=0
            yield f"{s}:{p}",(s,p,n)

def check_block(block,meta,k,tight):
    s,p,n=meta
    assert [block[key] for key in ("J","parity","n","k")]==[s,p,n,k]
    assert n<=17000 and k<=min(n,16)
    if n==0:
        assert k==0
        return (Q(0),)*5
    f=Q(block["transfer_fn"])
    err=Q(block["gram_res"])
    assert 0<f and err>=0
    vf=eps=c=0
    rho=1
    if k:
        b=block["head"]
        g,x,y,vf=(Q(b[key]) for key in ("gram","right","left","vf"))
        assert 0<=g<Q(".05") and min(x,y,vf)>=0
        inv=sqrt_up(1/(1-g))
        eps,c,rho=up(x*inv),up(y*inv),sqrt_up((1+g)/(1-g))
        assert eps<EPS and c<CROSS and rho<KOND
    target=(Q(".844")**2*2**52).__ceil__()
    rounding=n*(Q(1,2**27)+Q(120,2**48))+sqrt_up(n*k)*Q(vf,2**26)
    q=up(sqrt_up(Q(target,2**52)+err)+rounding)
    assert q<CP
    return (up(f**2),q,eps,c,rho)

def common_angle(vals,r,constants,tight):
    q,eps,c,rho=constants
    b=1/(r-q)
    eta=min(abs(abs(a)-r) for a in vals)
    margin=eta-rho*eps*(1+c*b)
    assert q<r and margin>0
    sig=up(sqrt_up((1+eps**2*b**2)*(1+c**2*b**2))*rho*eta/margin)
    # Angular L2 moments from the reciprocal binomial expansion.
    # sum_{k>=0} binom(k+h-1,h-1)^2 b^(2k)
    # has numerator sum binom(h-1,i)^2 b^(2i), denominator (1-b^2)^(2h-1).
    def power_mean(a,h):
        A,B=r*r,a*a
        numerator=sum(comb(h-1,i)**2*A**i*B**(h-1-i) for i in range(h))
        return up(numerator/abs(A-B)**(2*h-1))
    second=[power_mean(a,1) for a in vals]
    norms=[Q(1)]+[sqrt_up(sum(power_mean(a,h) for a in vals)) for h in (1,2,3)]
    linear=sum(sqrt_up(y) for y in second)
    if tight:
        # u_i^2 = P_{w_i}/|r^2-a_i^2|. Cauchy-Schwarz on u_i u_j
        # with the product of the two Poisson kernels improves opposite signs.
        w=[a/r if abs(a)<r else r/a for a in vals]
        sq=Q(0)
        for i,j in product(range(len(vals)),repeat=2):
            t=w[i]*w[j]
            assert abs(t)<1
            sq+=sqrt_up(second[i]*second[j]*min(1,(1+t)/(1-t)))
        linear=min(linear,sqrt_up(sq))
    # Iteratively produce sum_{a=0}^{j-1} b^{j-1-a}(b+sig*M)^a
    z=[up(sig*linear)]
    term=[1]
    for j in range(1,5):
        z.append(up(sig*linear*sum(v*norms[h] for h,v in enumerate(term))))
        term=convolve(term,[b,sig],j)
        term[0]+=b**j
    return z,margin

def isolated(vals,i,constants):
    q,eps,c,rho=constants
    a=vals[i]
    assert vals.count(a)==1
    s=Q(7,16)*min([abs(a)-CP]+[abs(a-b) for b in vals if a!=b])
    assert s>0 and abs(a)-s>q and all(abs(a-b)>2*s for b in vals if a!=b)
    # s is the nearest center distance at every point on this circle.
    b=1/(abs(a)-s-q)
    gap=s-rho*eps*(1+c*b)
    assert gap>0
    h=up(rho/gap)
    # Two-by-two comparison operator, positive entries. Use positive
    # root for the squared spectral norm without subtracting determinants.
    u,v,x,y=h,h*c*b,h*eps*b,b+h*eps*c*b*b
    diag1,diag2,dot=u*u+x*x,v*v+y*y,u*v+x*y
    big=up((diag1+diag2+sqrt_up((diag1-diag2)**2+4*dot**2))/2)
    return a,s,sqrt_up(big),gap

def collect(centers,blocks,tight):
    dims=dict(field_dims())
    assert set(centers)==set(dims)==set(blocks)
    assert sum((2*s+1)*n for s,p,n in dims.values())==1573**2
    assert sum(map(len,centers.values()))==50
    assert set(tag for tag,z in centers.items() if z)==set(R0)
    roots,arcs,plain={},[],[]
    info={"blocks":{}}
    for tag,meta in dims.items():
        vals=list(map(Q,centers[tag]))
        s,p,n=meta
        f2,q,eps,c,rho=check_block(blocks[tag],meta,len(vals),tight)
        info["blocks"][tag]={"n":n,"k":len(vals),"q":string(q),"eps":string(eps),
                             "c":string(c),"rho":string(rho)}
        constants=(q,eps,c,rho) if tight else (CP,EPS,CROSS,KOND)
        plain.append(((2*s+1)*f2,constants[0]))
        if not vals: continue
        radius=R0[tag]
        angular,margin=common_angle(vals,radius,constants,tight)
        info["blocks"][tag]["common_clearance_lower"]=string(margin,True)
        arcs.append((2*s+1,radius,angular))
        for i,a in enumerate(vals):
            if abs(a)>radius:
                roots[f"{tag}:{i}"]=isolated(vals,i,constants)
    assert len(roots)==38
    info["f2_upper"]=string(sum(f for f,_ in plain))
    print("D1573 blocks",len(dims),"exterior roots",len(roots),"max complementary norm",
          max(b["q"] for b in info["blocks"].values()),"weighted Frobenius^2 <=",info["f2_upper"])
    return roots,arcs,plain,info

def inner_radii(n,m,arcs,plain,caps):
    # Group lists with identical insertion count, total degree and occupied
    # bond count. The generating polynomial is multiplied once per insertion.
    def positive_power(x,p):
        assert x>=0 and p>=0
        res=Q(1)
        while p:
            if p&1: res=up(res*x)
            p//=2
            if p: x=up(x*x)
        return res
    def comp(p):
        assert p>=2
        return sum(f*positive_power(q,p-2) for f,q in plain)
    cache={}
    def cost(j,L):
        key=(j,L)
        if key not in cache:
            u=n-j-L
            unit=comb(n-L-1,j-1)*comp(u)
            arc=sum(w*r**(n-L)*z[j] for w,r,z in arcs)
            cache[key]=up(unit+arc)
        return cache[key]
    result=[up(comp(n)+sum(w*r**(n+1)*z[0] for w,r,z in arcs))]+[Q(0)]*m
    grouped={(0,0):Q(1)}
    for j in range(1,m+1):
        next_group={}
        for (L,k),w in grouped.items():
            for (ell,i),c in caps.items():
                if k+i>m: continue
                key=(L+ell,k+i)
                next_group[key]=next_group.get(key,Q(0))+w*c
        for (L,k),w in next_group.items():
            result[k]+=Q(factorial(k)*n,j)*w*cost(j,L)
        grouped=next_group
    return [up(x) for x in result]

def projection(nom,loc,pairs,L,R):
    # One exact (oblique) spectral projector Pi of the true T.
    a,s,M,clearance=loc
    h=abs(a-nom)
    assert h<s
    ny,ry=L[0][0],L[1][0]
    nx,rx=R[0][0],R[1][0]
    d=pairs["00:I"]
    assert 0<nx and 0<ny and d.ends()[0]>Q(".95")
    dx=up(rx*s*M/(s-h))
    dy=up(ry*s*M/(s-h))
    ds=d+interval(0,dx*dy)
    dl=ds.ends()[0]
    assert dl>Q(".94")
    # Bound the projected eigenvalue error. No orthogonality of Pi used.
    defects=abs(pairs["00:T"]-nom*d)+min(dy*rx,dx*ry)
    bx=d.ends()[0]/ny-dx
    by=d.ends()[0]/nx-dy
    assert min(bx,by)>0
    delta=up(min(defects/dl,s*M*rx/bx,s*M*ry/by))
    assert h+delta<s
    resolvent=up(s*M*(1+1/(s-h-delta)))
    return interval(nom,delta),ds,resolvent

def get_pairs(record,loc,caps):
    v=record["values"]
    nom=[Q(x) for x in v["a"]]
    assert len(nom)==3
    def observations(tag):
        x=v[tag]
        out=tuple([Q(y) for y in x[k]] for k in ("norms","res"))
        assert all(len(t)==3 and min(t)>=0 for t in out)
        return out
    L,R=observations("left"),observations("right")
    big=abs(loc[0])>Q(".915")
    present=set()
    pairs={}
    for i,j in product(range(3),repeat=2):
        l2=L[0][i]*R[0][j]
        def read_pair(key,op=None):
            tag=f"{i}{j}:{key}"
            if tag not in v["pairs"]:
                assert op is not None and not big and min(i,j)+int(key[1])>2
                pairs[tag]=interval(0,op*l2)
                return
            present.add(tag)
            x,e=map(Q,v["pairs"][tag])
            assert e>=0
            if op is not None: e+=TAU*l2
            pairs[tag]=interval(x,e)
        read_pair("I")
        read_pair("T")
        for (ell,k),c in caps.items():
            if i+j+k<=4: read_pair(f"{ell}{k}",c)
    assert present==set(v["pairs"])
    return nom,pairs,L,R

def jet(record,loc,caps):
    nom,pairs,L,R=get_pairs(record,loc,caps)
    leading,ds,g0=projection(nom[0],loc,pairs,L,R)
    y=[leading]
    inv0=Q(1,nom[0])
    corrections=[]
    for m in range(1,5):
        pivot=nom[m] if m<=2 else Q(0)
        p=y+[interval(pivot)]
        inv=reciprocals(p)
        # D=T-p+sum_{ell,k} p^{-ell} v^k Q_{ell,k}.
        # Compare actual and nominal D_0,D_1,D_2 by their explicit formulas.
        change=[abs(p[0]-nom[0])]
        change.append(abs(p[1]-nom[1])+caps[1,1]*abs(inv[1][0]-inv0)+TAU*abs(inv0))
        if m>=2:
            change.append(abs(p[2]-nom[2])
                +caps[1,1]*abs(inv[1][1]+nom[1]*inv0**2)
                +caps[1,2]*abs(inv[1][0]-inv0)
                +caps[2,2]*abs(inv[2][0]-inv0**2)
                +TAU*(abs(nom[1])*inv0**2+abs(inv0)+inv0**2))
        norm=[abs(z) for z in p]
        norm[0]+=T
        for (ell,k),cap in caps.items():
            for j in range(k,m+1):
                norm[j]+=cap*abs(inv[ell][j-k])
        norm=list(map(up,norm))

        def side(data):
            sizes,measured=data
            out=convolve(sizes,norm,m)
            for j in range(min(2,m)+1):
                out[j]=measured[j]+sum(sizes[i]*change[j-i] for i in range(j+1))
            return list(map(up,out))

        # Neumann majorant, evaluated by convolution recursion.
        inverse=[g0]
        for j in range(1,m+1):
            inverse.append(up(g0*sum(norm[i]*inverse[j-i] for i in range(1,j+1))))
        error=up(convolve(convolve(side(L),inverse,m),side(R),m)[m])
        corrections.append(error)
        # First term w^tDu, keeping all signed measurements.
        direct=interval(0)
        for i,j in product(range(3),repeat=2):
            r=m-i-j
            if r<0: continue
            tag=f"{i}{j}:"
            if r==0:
                direct+=pairs[tag+"T"]
            direct-=p[r]*pairs[tag+"I"]
            for ell,k in caps:
                if k<=r:
                    direct+=inv[ell][r-k]*pairs[tag+f"{ell}{k}"]
        y.append(interval(pivot)+(direct+interval(0,error))/ds)
    report={"jet":[x.report(52) for x in y],"projected_overlap":ds.report(26),
            "inverse_bound":string(g0),"corrections":[string(t,False,52) for t in corrections],
            "circle_radius":string(loc[1]),"clearance_lower":string(loc[-1],True)}
    return y,report

def estimate(header,ordinary,responses,tight=False):
    caps=insertion_caps(tight)
    roots,arcs,plain,info=collect(header["centers"],ordinary["blocks"],tight)
    assert set(roots)==set(responses)
    assert sum(abs(a)>Q(".915") for a,*_ in roots.values())==13
    jets={}
    info["roots"]={}
    info["mode"]="blockwise Poisson" if tight else "common Parseval"
    for name,loc in roots.items():
        jets[name],info["roots"][name]=jet(responses[name],loc,caps)
    def moments(n,m):
        error=inner_radii(n,m,arcs,plain,caps)
        result=[interval(0,r) for r in error]
        for name,a in jets.items():
            weight=2*int(name.split(":")[0])+1
            for k,c in enumerate(polynomial_power(a[:m+1],n)):
                result[k]+=c*(weight*factorial(k))
        info[str(n)]={"moments":[x.report(40) for x in result],
                      "interior_radii":[string(t,False,58) for t in error]}
        for j,x in enumerate(result): print("m",n,j,*x.report(20))
        return [x.ends() for x in result]
    lower={224:moments(224,2),312:moments(312,4)}
    # Additional finite-ring Rayleigh comparison, independent of the
    # large-n asymptotic argument. Keep the exact extensive shift.
    (l0,h0),(l1,h1)=moments(2496,1)
    assert l0>0
    rayleigh=I(l1*D//1,h1*D//1)/I(l0*D//1,h0*D//1)+2496*(K-OLD)
    assert rayleigh.u<0
    info["rayleigh_2496"]=rayleigh.report(36)
    print("2496 direct shifted Rayleigh interval",*rayleigh.report(28))
    return lower,info
