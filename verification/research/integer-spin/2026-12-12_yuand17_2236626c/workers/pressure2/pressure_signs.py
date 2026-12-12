"""Small rational pressure checks. No floating-point numerical assumptions.

By default only checks implications of the explicit scalar boxes. With
--records, independently derive each box from the two input spectra.
See PRESSURE.md for the additional matrix checks that prove those spectra.
"""
from fractions import Fraction as F
from math import ceil
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError("Assertions required")
ROOT = Path(__file__).resolve().parents[2]
SHIFT = F("4.76124821542906")
MULT = {0:1,6:12,10:20,12:12,15:15}
CUTS = {4:F("-16.5"), 5:F("-21.25"), 6:F(-26), 7:F("-30.75"), 8:F("-35.5")}
XY = F("4.416")
assert 4*XY**2 > 78
assert sum(MULT.values()) == 60
assert min(1-j+j//2+j//3+j//5 for j in range(30)) >= 0
# The first row is exactly the rounded even-only assumption in INTERFACES.
# The second uses odd moments also. Each parseable decimal is a rational.
ROWS = [
    (F(8),("1.01626","1.016267",".000097"),
     {4:("0","40.081"),6:("3.937","4"),8:("0","1.911")},("-.055","0","1")),
    (F(17,2),("1.014917","1.014919",".000094"),
     {4:("62.481","62.483"),5:("2.1565","2.1566"),6:("4.8456","4.8459"),
      7:("1.5137","1.5138"),8:("2.1094","2.1099")},("-.04875",".142","1")),
]
def down(x):
    return f"{(x*10**12)//1}e-12"

def up(x):
    return f"{ceil(x*10**12)}e-12"

def pos(x):
    """Upper bound for exp(-x) for nonnegative x."""
    assert x>=0
    a=b=F(1)
    for k in range(1,33):
        b=b*x/k
        a+=b
    return 1/a

def powers(t,m):
    """Upper bound for the trace on all selected copies, exponent t."""
    return sum(a*b * m[i+j+4][(a*b)>0]
               for i,a in enumerate(t) for j,b in enumerate(t) if a*b)

def poly(t,x):
    return x**4 * (t[0]+x*t[1]+x*x*t[2])**2

def threshold(predicate):
    d=10**8
    i,j=d//2,d*2
    assert not predicate(F(i,d)) and predicate(F(j,d))
    while j-i>1:
        k=(i+j)//2
        if predicate(F(k,d)):
            j=k
        else:
            i=k
    q=F(j,d)
    assert predicate(q)
    return q

def cap(b,mu,m,t,show=True):
    l,u,v=mu
    assert 1<l<=u and v>0 and t[2]==1 and t[1]>=0 and F(-1,4)<t[0]<0
    s=powers(t,m)
    def exclude(x):
        if x<=u:
            return False
        y=l-v/(x-u)
        return y>F(1,2) and poly(t,x)+poly(t,y)>s
    h=threshold(exclude)
    y=l-v/(h-u)
    assert F(1,2)<y<l and poly(t,h)+poly(t,y)>s
    # Separate absolute test for all remaining selected modes.
    even=(t[0],F(0),F(1))
    a=powers(even,m)
    gamma=threshold(lambda g:g>F(1,2) and poly(even,l)+poly(even,g)>a)
    assert gamma<l
    z=1/(b*XY)
    gain=z-b*XY*z*z/(2*(1-z*z/12))
    assert 0<z<1 and gain>0
    def thermal(n):
        assert n>=8 and n%2==0
        q=pos(n*gain)
        r=pos(n*z)
        assert 0<q<1 and 0<r<1
        scalar=h**n+m[8][1]*gamma**(n-8)
        return scalar*(1+(3+2*r/(1-r))*q/(1-q))
    if show:
        print("beta",b,"h upper",h,"exclusion y >",down(y),"gamma upper",gamma)
        for n in range(192,241,8):
            print("width",n,"F <",up(thermal(n)+F(1,10**22)))
    return thermal

def original(mu,m):
    """Use only the one-bond norm and the full trace in the seam bound."""
    l,u,v=mu
    g,h=F(".949"),F("1.01771")
    t=(F("-.055"),F(0),F(1))
    assert g<l and poly(t,l)+poly(t,g)>powers(t,m)
    assert u+v/(l-g)<h
    z=F(2,75)
    q,r=F(".987"),F(".003")
    assert F("4.7")**2>22
    assert pos(z-8*F("4.7")*(1/(1-z*z/2)-1))<q and pos(224*z)<r
    d=1-q**224*(3+2*r/(1-r))
    assert d>0 and h**224+m[8][1]*g**216<61*d
    print("Original even-only proof: F224(8)<61")
    # The scalar damping test is also verified independently.
    a,c=F(".0014"),F(".000262")
    mid=ex(462*a)[1]*(1+(61*ex(-8*a)[1]-1)*ex(F(-908,224))[1])
    assert 0<mid<F("3.89") and mid**3 < F("7.68")**2
    assert (F("7.68")*ex(-462*c)[1]-1)*ex(F(924,336))[1]<91
    print("With the two energy assumptions the coefficient at 336 is below 91")

# Everything below uses finite spectral enclosures as inputs only.
GRID=10**36
def ex(x):
    """Return rational bounds for exp(x) with |x|<=64."""
    x=F(x)
    assert abs(x)<=64
    a,b=abs(x.numerator),512*x.denominator
    # Positive Taylor expansion with upward and downward rounding.
    s=t=l=u=GRID
    for j in range(1,21):
        s=s*a//(b*j)
        t=-((-t*a)//(b*j))
        l+=s
        u+=t
    u+=2*(-((-t*a)//(21*b)))
    for _ in range(9):
        l,u=l*l//GRID,-((-u*u)//GRID)
    assert 0<l<=u
    if x<0:
        return F(GRID,u),F(GRID,l)
    return F(l,GRID),F(u,GRID)

def gridexp(x,side):
    y=ex(x)[side]*GRID
    return (ceil(y) if side else y//1)

def auxiliary(b,rec):
    assert len(rec["blocks"])==63 and rec["scale"]==2**36 and rec["radius_1e12"]==2000
    a=[0]*3
    z=[0]*3
    dims=[0]*3
    trash=gridexp(-60,1)
    for key,blk in rec["blocks"].items():
        i,j,p=map(int,key.split("."))
        n=2*j+1
        assert 0<=i<=2 and 0<=j<=14 and len(blk["centers"])==blk["n"]
        dims[i]+=n*blk["n"]
        for w in blk["centers"]:
            t=b*(F(w,2**36)+i*SHIFT+F("4.7612"))
            assert t>=0
            if t>=60:
                z[i]+=n*trash
            else:
                l,h=ex(-t)
                a[i]+=n*((l*GRID)//1)
                z[i]+=n*ceil(h*GRID)
    assert dims==[137**2*5**i for i in range(3)]
    f=1-b*F(2,10**9)
    assert min(a)>0 and f>0
    low=F(a[1],z[0])*f*f
    high=F(z[1],a[0])/(f*f)
    var=F(z[2],a[0])/(f*f)-low**2
    return low,high,var

def load(name):
    p=ROOT/"workers"/"sources"/name
    return [json.loads(l) for l in p.read_text("utf-8-sig").splitlines() if l.startswith("{")]

def levels(n):
    rec=(load("eight_m0.txt")+load("eight_m1.txt")+load("eight_guards.txt")
         if n==8 else load(f"short{n}.txt"))
    guards={r["mag"]:F(r["lower"]) for r in rec if "k" not in r and r["margin"]>0}
    eps=F(1,2**20)
    cut=CUTS[n]-eps
    if n<8:
        assert set(guards)==({3} if n%2==0 else set(range(3,2*n+1)))
        assert min(guards.values())>cut
    else:
        assert guards=={2:F("-37.25")-eps,3:F("-36.5")-eps}
    lines=[r for r in rec if "k" in r]
    rows={(r["mag"],r["k"],r["angle"]-15*(n%2)):r for r in lines}
    assert len(rows)==len(lines)
    coeff=[1]
    for _ in range(n):
        coeff=[sum(coeff[max(0,i-4):i+1]) for i in range(len(coeff)+4)]
    low={h:[] for h in MULT}
    extra=[]
    for m in range(2 if n==8 else 3):
        for h in MULT:
            dim=0
            for k in range(n if m else n//2+1):
                r=rows.pop((m,k,h))
                assert r.get("n",n)==n and r["pivot_margin"]>0
                d=r["pivots"]-len(r["low"])
                assert d>=0
                if d:
                    assert r["LMI_margin_down_1e8"]>r["solve_cost_up_1e8"]>=0
                j=1 if m or (2*k)%n==0 else 2
                dim+=r["dim"]*j
                l=[(F(x,10**9),F(y,10**9)) for x,y in r["low"]]
                assert all(x<=y<cut for x,y in l)
                assert all(y<x1 for (_,y),(x1,_) in zip(l,l[1:]))
                low[h].extend((2 if m else j)*l)
            assert dim==coeff[2*n+m]
        if not m and n==8:
            x,y,z=sorted(low[0])
            assert x[1]<y[0] and y[1]<guards[2]<z[0] and z[1]<guards[3]
            extra=[z,z]
    assert not rows
    return low,extra,cut

def moments(n,b,spec):
    low,extra,cut=spec
    a=z=0
    for h,w in MULT.items():
        ls=low[h]
        d=5**n-len(ls)-len(extra)
        assert d>=0
        a+=w*sum(gridexp(-b*(n*SHIFT+y),0) for _,y in ls)
        z+=w*(sum(gridexp(-b*(n*SHIFT+x),1) for x,_ in ls+extra)
              +d*gridexp(-b*(n*SHIFT+cut),1))
    return F(a,60*GRID),F(z,60*GRID)

def main():
    args=set(sys.argv[1:])
    assert args<={"--records","--explore"}
    if args:
        rec=json.loads((ROOT/"checks"/"auxiliary137.json").read_text(encoding="utf-8"))
        spec={n:levels(n) for n in CUTS}
    for b,box,row,p in ROWS:
        mu=tuple(map(F,box))
        m={k:tuple(map(F,v)) for k,v in row.items()}
        t=tuple(map(F,p))
        if args:
            lo,hi,v=auxiliary(b,rec)
            print("aux box",b,down(lo),up(hi),up(v))
            assert mu[0]<=lo<=hi<=mu[1] and 0<v<=mu[2]
            for n,x in m.items():
                a,z=moments(n,b,spec[n])
                assert x[0]<=a<=z<=x[1]
                print("A",n,down(a),up(z))
        if b==8:
            original(mu,m)
        bound=cap(b,mu,m,t)
        assert bound(224)<(61 if b==8 else 50)
    if "--explore" in args:
        for i in range(11):
            b=F(160+i,20)
            mu=auxiliary(b,rec)
            m={n:moments(n,b,spec[n]) for n in (4,6,8)}
            t=(F(-5,100),F(0),F(1))
            bound=cap(b,mu,m,t,False)
            print("even only",b,"F200 F216 F224 F232",*(up(bound(n)) for n in [200,216,224,232]))

if __name__=="__main__":
    main()
