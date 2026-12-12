"""Independent finite-ring moment implications from recorded residuals.

Reads only the small reports and tensor, never the producer's routines.
Use --partial before the reports are complete. Run without options for the
full acceptance test. The input readings themselves must be separately audited.
"""
from fractions import Fraction as F
from pathlib import Path
from itertools import product
from math import ceil
import sys,json
from stationary_recheck import read_tensor,HASH
from roundoff_recheck import dense,digits
if not __debug__:raise RuntimeError("Enable assertions")
HOME=Path(__file__).resolve().parents[1]/"energy"
N=384
U=10**35
Q=F(".8441");EPS=F("1e-7");A=F("1.055");CROSS=F(".0093")
CUT=F(".895")
K=F("13.5");V=F("121.5");W=F("243")
ZT=F("3e-21");ET=F("5e-18");EB=F("1e-16");ED=F("1e-20")
H=F("1.01")
def lo(v):return F(v*U//1,U)
def hi(v):return -lo(-v)

class Box:
    def __init__(self,a,b=None):
        b=a if b is None else b
        assert a<=b
        self.l=lo(F(a));self.u=hi(F(b))
    def __add__(x,y):
        y=box(y)
        return Box(x.l+y.l,x.u+y.u)
    __radd__=__add__
    def __neg__(x):return Box(-x.u,-x.l)
    def __sub__(x,y):return x+(-y)
    def __rsub__(x,y):return y+(-x)
    def __mul__(x,y):
        y=box(y)
        p=[a*b for a,b in product((x.l,x.u),(y.l,y.u))]
        return Box(min(p),max(p))
    __rmul__=__mul__
    def inv(x):
        assert x.l*x.u>0
        return Box(1/x.u,1/x.l)
    def __truediv__(x,y):return x*box(y).inv()
    def __rtruediv__(x,y):return x.inv()*y
    def __pow__(x,n):
        assert n>0
        vals=[x.l**n,x.u**n]
        if x.l*x.u<=0:vals.append(0)
        return Box(min(vals),max(vals))
    def __abs__(x):return max(abs(x.l),abs(x.u))
    def decimal(x):return (float(x.l),float(x.u))
    def endpoint(x):return (x.l*U,x.u*U)
def box(x):return x if isinstance(x,Box) else Box(x)
def pm(x,r):return Box(x-r,x+r)

def dimension(d,s,z):
    n=sum(d[j]*d[k] for j in d for k in d if abs(j-k)<=s<=j+k)
    swaptrace=(-1)**s*sum(d[j] for j in d if 2*j>=s)
    assert not (n+z*swaptrace)%2
    return (n+z*swaptrace)//2

def bound(r,d=None):
    assert r>Q
    v=0 if d is None else A/d
    return v+(1+CROSS*v)/(r-Q)

def circle(c,r):
    assert 1>r>Q
    d=min((abs(abs(z)-r) for z in c),default=None)
    if d is not None:assert d>0
    X=bound(r,d)
    delta=min(F(".001"),1/(18*X))
    assert X*(EPS+K*delta/r+(V/r+W/r**2)*delta**2/2)<1
    return delta

def analyze(row):
    n=row["n"]
    assert 0<n<=17000 and row["sha"]==HASH
    assert F(row["transfer_fn"])<25 and F(row["deflated_fn"])<25
    assert F(row["chol_frob"])<150 and F(row["residual_reading"])<F("1e-6")
    c=list(map(F,row["centers"]))
    assert len(c)==row["k"]<=16
    if c:
        assert max(map(abs,c))<F("1.001")
        assert F(row["U_fn"])<5 and F(row["V_fn"])<6
        assert F(row["gram"])<F(".05") and F(row["right"])<F("1e-8")
        assert F(row["left"])<F(".009")
    # A fixed inner disk, then one annulus directly after each cluster
    # whose moduli differ by less than 0.004. No optimizer is used.
    first=F(".8485")
    clusters=[]
    for z in sorted(abs(a) for a in c if first<abs(a)<=CUT):
        if not clusters or z>clusters[-1][-1]+F(".004"):clusters.append([])
        clusters[-1].append(z)
    ext=[i for i,z in enumerate(c) if abs(z)>CUT]
    far=min((abs(c[i]) for i in ext),default=F(1))
    r=first;d=circle(c,r)
    limits=[(r,d,3*n)]
    for u in clusters:
        rr=min(u[-1]+F(".0022"),(u[-1]+far)/2)
        assert rr<far and rr>r and sum(r<abs(z)<rr for z in c)==len(u)
        dd=circle(c,rr)
        limits.append((rr,min(d,dd),len(u)))
        r,d=rr,dd
    assert sum(abs(z)>r for z in c)==len(ext)
    errors=[hi(sum(t*R**N*(2 if k==2 else 1)/D**k for R,D,t in limits)) for k in range(3)]
    heads={}
    for i in ext:
        a=c[i]
        gap=min([abs(a)-Q]+[abs(a-z) for j,z in enumerate(c) if i!=j])
        b=gap*F(".49")
        assert abs(a)-b>Q and all(abs(a-z)>2*b for j,z in enumerate(c) if i!=j)
        J=bound(abs(a)-b,b)
        assert J*EPS<1
        # A simple root starts outside r. It cannot cross r while leakage
        # is restored, even if its protective disk meets that circle.
        heads[i]=(a,b,ceil(J/(1-J*EPS)))
    return errors,heads

def head(record,loc):
    assert record["sha"]==HASH
    p={k:F(v) for k,v in record["measured"].items()}
    c,s,M=loc
    d=p['d'];a=p['ytx']/d;b=p['ybx']/(a*d)
    assert F(".95")<d<F("1.05") and F(".89")<abs(a)<H and abs(b)<1
    assert all(F(".991")<p[k]<F("1.009") for k in ("nx","ny"))
    h=abs(c-a);assert h<s
    ex,ey=p["rx"]+ET,p["ry"]+ET
    dx,dy=(hi(e*s*M/(s-h)) for e in (ex,ey))
    assert max(dx,dy)<F("1e-5")
    den=pm(d,dx*dy+ED)
    assert den.l>0
    # An alternative eigenvalue allowance. y^T(T-a)x vanishes at the
    # measured point. Pair the right residual against P^*y-y.
    ea=hi((H*ET+ZT*(ex+ET)+dy*ex)/den.l)
    assert h+ea<s
    red=hi(s*M/(s-h-ea))
    lam=pm(a,ea)
    bx=p["nbx"]+EB;by=p["nby"]+EB
    l=pm(p["ybx"],2*EB+dy*bx+dx*by+K*dx*dy)
    db=l/(lam*den)
    # Enclose each pairing in the exact numerator independently.
    dist=H*(dx+dy)+dx*dy
    z1=pm(p["v"],F("1e-14")+V*dist)
    z2=pm(p["w"],F("1e-14")+W*dist)
    nu=p["nu"]+ED;nv=p["nv"]+ED
    assert max(nu,nv)<100
    br=pm(p["byu"],(EB+K*dy)*nu+ZT*(K*H+EB))
    bl=pm(p["vbx"],(EB+K*dx)*nv+ZT*(K*H+EB))
    yr=pm(p["yu"],(ZT+dy)*nu+ZT*(H+ZT))
    xl=pm(p["vx"],(ZT+dx)*nv+ZT*(H+ZT))
    vu=pm(p["vu"],ZT*(nu+nv+ZT))
    vtu=pm(p["vtu"],nv*F("2e-16")+ZT*(F("1.5")*nu+F("2e-16")))
    f=K*abs(lam.inv())+abs(db)
    rr=hi(p["ru"]+F("5e-16")+abs(lam.inv()-1/a)*bx+abs(db-b)*H+dx*f+ea*nu)
    rl=hi(p["rv"]+F("5e-16")+abs(lam.inv()-1/a)*by+abs(db-b)*H+dy*f+ea*nv)
    num=z1/(2*lam)+z2/(2*lam**2)-db*l/lam**2
    num+=(br+bl)/lam-db*(yr+xl)-lam*vu+vtu
    dc=(num+pm(0,red*rr*rl))/den
    return [lam**N,N*lam**(N-1)*db,N*lam**(N-2)*((N-1)*db**2+2*lam*dc)]

def main():
    dense();digits()
    assert F("7.03e-8")+F("1.001e-8")<EPS/F("1.027")
    assert (F(".009")*F("1.00001")+F("7.03e-8"))*F("1.027")<CROSS
    assert F("1.026")*F("1.027")<A
    assert (Q-F("2e-7"))**2>F(".844")**2+F("1.00001e-6")+F("5e-7")
    partial="--partial" in sys.argv
    data=json.loads((HOME/"blocks.json").read_text())
    rows=data["blocks"]
    t=data["tensor"]
    assert t["sha"]==HASH and t["dimension"]==1573 and max(map(F,t["channel_norms"]))<F("1.5")
    file=HOME/"jets.json"
    obs=json.loads(file.read_text())["records"] if file.exists() else {}
    d,_=read_tensor()
    tails=[F(0)]*3;total=[Box(0)]*3
    counts=[0,0,0]
    for s,sig in product(range(21),(1,-1)):
        name=f"{s}:{sig}";mult=2*s+1
        if name not in rows and partial:continue
        r=rows[name];n=dimension(d,s,sig)
        assert (r["n"],r["J"],r["parity"])==(n,s,sig)
        counts[0]+=mult*n
        if not n:continue
        errors,heads=analyze(r)
        for k in range(3):tails[k]+=mult*errors[k]
        counts[1]+=len(heads)
        for i,loc in heads.items():
            key=f"{name}:{i}"
            if key not in obs and partial:continue
            vals=head(obs[key],loc)
            for k in range(3):total[k]+=mult*vals[k]
            counts[2]+=1
    print("rows, weighted dim, heads, measured",len(rows),*counts)
    print("tail errors",list(map(float,tails)))
    print("explicit partial total",[v.decimal() for v in total])
    if partial:return
    assert len(rows)==42 and counts==[1573**2,len(obs),len(obs)]
    norm,mean,raw=(u+pm(0,t) for u,t in zip(total,tails))
    assert norm.l>0
    mean=mean/norm;raw=raw/norm;var=raw-mean**2
    changed=mean+N*(F("4.76124821542906")-F("4.76124819623059"))
    for key,v in (("norm",norm),("mean",mean),("raw",raw),("variance",var),("recentered",changed)):
        print(key,v.decimal(),"units of 1e-35",v.endpoint())
    assert changed.l>=F("-0.000018") and changed.u<=F("0.000001")
    assert var.u<=F("0.00001019")
    print("384-site trial moment premise verified from residual readings")

if __name__=="__main__":main()
