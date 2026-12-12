"""Certified moment bounds for the non-explicit fourth-order companion roots."""
from fractions import Fraction as F
from math import comb,factorial
from core import HERE,up,jwrite
from contours import check_block,resolvent,EPS
import json,sys

def tile(l,k):
    assert 1<=l<=k
    # Number of ordered length-k words hitting all l bonds.
    onto=sum((-1)**(l-j)*comb(l,j)*j**k for j in range(l+1))
    return F(3,2 if l<=2 else 1)*F(9**k*onto,factorial(k))
C={(l,k):tile(l,k) for k in range(1,5) for l in range(1,k+1)}
def tile_polynomial(d,l):
    return sum(d**k*C[l,k] for k in range(l,5))

def circles(block,length=384):
    check_block(block)
    n=block["n"];mult=2*block['J']+1
    if not n:return {"heads":[],"errors":[0]*5}
    vals=list(map(F,block["centers"]))
    # Search on doubles. Each selected point is checked again in rationals.
    options=[]
    for ri in range(8451,8671):
        r=ri/10000
        sep=min((abs(abs(float(z))-r) for z in vals),default=1e8)
        if sep<1e-8:continue
        M=1.07/sep+(1+.0107/sep)/(r-.845)
        du=(1/M-1.e-6)*.059
        if du<=0:continue
        di=int(du*10**12)
        if di<1:continue
        d=di/10**12
        p=[sum(float(C[j,k])*d**k for k in range(j,5)) for j in range(1,5)]
        if M*(1.e-6+sum(q/r**l for l,q in enumerate(p,1)))>.999:continue
        for e in [2,2.5,3,3.5,4,5]:
            wi=round(e*d**.5*1e8)
            w=wi/1e8
            m=(block["transfer_fn"]+.001)**2+n*(4*w**2+sum((z/w**l)**2 for l,z in enumerate(p,1)))
            options.append((m*r**(length-2)/d**4,ri,di,wi))
    _,ri,di,wi=min(options)
    r=F(ri,10000);d=F(di,10**12);w=F(wi,10**8)
    sep=min((abs(abs(z)-r) for z in vals),default=F(10**8))
    M=resolvent(r,sep)
    p=[tile_polynomial(d,l) for l in range(1,5)]
    assert M*(EPS+sum(z/r**l for l,z in enumerate(p,1)))<1
    m=(F(block["transfer_fn"])+F(".001"))**2+n*(4*w**2+sum((z/w**l)**2 for l,z in enumerate(p,1)))
    return dict(radius=r,time=d,delay=w,frob2=up(m,10**12),
                heads=[i for i,z in enumerate(vals) if abs(z)>r],
                errors=[up(mult*factorial(k)*m*r**(length-2)/d**k,10**38) for k in range(5)])

def main():
    data=json.loads((HERE/"blocks.json").read_text())
    out={}
    for name,block in data["blocks"].items():
        a=circles(block);out[name]=a
        if block["J"]<=6:
            print(name,len(a["heads"]),float(a.get("radius",0)),float(a.get("time",0)),float(a["errors"][4]))
    print("total",len(out),"blocks",sum(len(a["heads"]) for a in out.values()),"heads", [float(sum(a["errors"][k] for a in out.values())) for k in range(5)])
    if '--record' in sys.argv:jwrite(HERE/"four_circles.json",out)
if __name__=="__main__":main()
