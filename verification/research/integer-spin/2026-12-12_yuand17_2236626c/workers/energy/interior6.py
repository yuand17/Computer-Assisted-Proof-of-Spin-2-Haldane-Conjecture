"""Order-six interior bounds by angular integration of the trace-log series.

Only rational operations and integer roots below. CP bounds use the
separate positive_cone.py comparison. All lower moments are included.
"""
from fractions import Fraction as F
from math import factorial,comb,isqrt
from functools import cache
import json,sys
from core import HERE,rootup,up,jwrite
from contours import Q,EPS,RHO,CROSS,resolvent,check_block
from four_circles import circles

R={"0:-1":85596,"0:1":85064,"1:-1":84992,"1:1":85137,
   "2:-1":85850,"2:1":84961,"3:-1":85449,"3:1":85750}
GRID=10**18
K=F("1.011");V=F("4.201");Y=F("2.073")
assert Y**2>K**2*V
def tile(l,k):
    if k==1:return Y
    onto=sum((-1)**(l-j)*comb(l,j)*j**k for j in range(l+1))
    return K**(l-1)*V*F(9**(k-2)*onto,factorial(k))
C={(l,k):tile(l,k) for k in range(1,7) for l in range(1,k+1)}

@cache
def count(k,j,L):
    if j==0:return F(int(k==L==0))
    return sum(c*count(k-h,j-1,L-l) for (l,h),c in C.items() if h<=k and l<=L)

def angular(rr,vals,nseg=384):
    # Difference between full resolvent and Q-compression resolvent has
    # rank <= k. Integrate the low-rank factor times the telescoping sum.
    m=min(vals);dist=min(abs(v-rr) for v in vals)
    t=1/(rr-Q)
    den=EPS*(1+CROSS*t)
    Z=[0]*7
    for i in range(nseg):
        rad=dist**2+rr*m*F(i,nseg)**4
        d=F(isqrt(rad.numerator*GRID**2//rad.denominator),GRID)
        assert d>RHO*den
        h=up(RHO/(d-RHO*den),GRID)
        W=rootup((1+(t*EPS)**2)*(1+(t*CROSS)**2),GRID)*h
        a=h;b=CROSS*t*h;c=EPS*t*h;e=t+CROSS*EPS*t*t*h
        N=up((rootup((a+e)**2+(b-c)**2,GRID)+rootup((a-e)**2+(b+c)**2,GRID))/2,GRID)
        assert N>=t
        w=len(vals)*F(2*i+1,nseg**2)
        Z[0]+=up(w*W,GRID)
        S=F(0)
        for j in range(1,7):
            S=up(S*t+N**(j-1),GRID)
            Z[j]+=up(w*W*S,GRID)
    return Z

def prepare(key,block):
    check_block(block)
    n=block["n"]
    if not n:return None
    head=circles(block)
    b=dict(J=block["J"],dim=n,frob2=(F(block["transfer_fn"])+F(".001"))**2,
           heads=head["heads"],radius=Q,integrals=[F(0)]*7)
    if block["k"]:
        r=F(R[key],10**5)
        vals=list(map(lambda z:abs(F(z)),block["centers"]))
        assert r>Q and EPS*resolvent(r,min(abs(v-r) for v in vals))<1
        assert [i for i,v in enumerate(vals) if v>r]==head["heads"]
        b.update(radius=r,integrals=angular(r,vals))
    return b

def errors(b,n=384,maxdegree=6):
    assert n>=12 and n%2==0
    if not b:return [F(0)]*(maxdegree+1)
    w=2*b["J"]+1
    f=F(b["frob2"]);q=Q
    r=F(b["radius"]);Z=list(map(F,b["integrals"]))
    ans=[up(w*(f*q**(n-2)+r**(n+1)*Z[0]),10**45)]
    for k in range(1,maxdegree+1):
        z=0
        for j in range(1,k+1):
            for L in range(j,k+1):
                pure=f*q**(n-j-L-2) if n-j-L>=2 else b["dim"]*q**(n-j-L)
                z+=F(n,j)*count(k,j,L)*(comb(n-L-1,j-1)*pure+r**(n-L)*Z[j])
        ans.append(up(w*factorial(k)*z,10**45))
    return ans

def build():
    blocks=json.loads((HERE/"blocks.json").read_text())["blocks"]
    z={};seen=set();dim=0
    for name,b in blocks.items():
        assert name==f"{b['J']}:{b['parity']}"
        p=prepare(name,b)
        if p is None:continue
        seen.update(f"{name}:{s}" for s in p["heads"])
        dim+=(2*p["J"]+1)*p["dim"]
        z[name]=p
    assert seen==set(json.loads((HERE/"total4.json").read_text())["jets"])
    assert len(blocks)==42 and dim==1573**2
    return z

def totals(z,n=384,maxdegree=6):
    return [sum(v) for v in zip(*(errors(b,n,maxdegree) for b in z.values()))]

if __name__=="__main__":
    z=build()
    for name,p in z.items():
        if p["heads"]:print(name,*[float(x) for x in errors(p)[-2:]])
    for n in (160,180,190,200,210,220,230,240,256,272,288,304,320,336,352,368,384):
        print(n,*[f"{float(t):.5g}" for t in totals(z,n)])
    assert totals(z)[6]<F(".0002")
    if "--record" in sys.argv:jwrite(HERE/"interior6.json",z)
