"""Rational complementary contour and individual eigenvalue tests on the D1573 trial."""
from fractions import Fraction as F
from math import ceil
import json,sys
from core import HERE,SHA,up,jwrite

N=384
Q=F(".845")
EPS=F("0.000001")
RHO=F("1.07")
CROSS=F("0.01")

def check_block(block):
    n=block["n"]
    if n==0:return
    assert block["sha"]==SHA and n<=17000
    assert F(block["transfer_fn"])<25 and F(block["deflated_fn"])<25
    assert F(block["chol_frob"])<150 and F(block["residual_reading"])<F("0.000001")
    k=block["k"]
    assert 0<=k<=16
    if k:
        assert F(block["U_fn"])<5 and F(block["V_fn"])<6
        assert F(block["gram"])<F(".05") and F(block["right"])<F("0.00000001")
        assert F(block["left"])<F(".009")
    assert len(block["centers"])==k
    assert all(abs(F(x))<F("1.001") for x in block["centers"])

def resolvent(rad,dist):
    # Bound for the exactly corrected triangular matrix.
    assert rad>Q and dist>0
    return RHO/dist+(1+RHO*CROSS/dist)/(rad-Q)

def shell_bound(vals,r):
    assert r>Q
    d=min((abs(abs(a)-r) for a in vals), default=F(10**8))
    if not d:return None
    M=resolvent(r,d)
    delta=min(F(".002"),F(1,20)/M)
    if M*(EPS+17*delta+270*delta**2)>=1:return None
    return delta

def bound(vals,mult=1):
    r,delta,mass=vals
    return [up(mult*F(mass)*r**N/delta**k*(2 if k==2 else 1),10**34) for k in range(3)]

def search(vals,mass,lo,hi,sector,skip_limit):
    # Small dyadic grid of decimal rational radii. Any successful circle
    # counts by homotopy. 'mass' bounds the number of roots in its shell.
    options=[]
    for j in range(lo,hi+1,2):
        r=F(j,10000)
        if any(abs(v)>r and abs(v)<=skip_limit for v in vals):continue
        if any(abs(v)<=r and abs(v)>skip_limit for v in vals):continue
        delta=shell_bound(vals,r)
        if delta is None:continue
        delta=F(delta*10**13//1,10**13)
        if delta<=0:continue
        options.append((r,delta,mass))
    assert options,(sector,lo,hi,skip_limit)
    return min(options,key=lambda p:float(p[0])**N/float(p[1])**2)

def split(block,cut=F(".895")):
    check_block(block)
    n=block["n"];s=block["J"];mult=2*s+1
    if not n:return dict(heads=[],error=[0,0,0],circles=[])
    vals=list(map(F,block["centers"]))
    main=[]
    for i in range(8490,8701,5):
        r=F(i,10000);delta=shell_bound(vals,r)
        if delta is not None:
            delta=F(delta*10**13//1,10**13)
            if delta>0:main.append((r,delta,3*n))
    assert main
    # A shell counts only at a common parameter radius for both boundaries.
    optional=search(vals,1,8490,9300,s,cut) if any(F(".849")<abs(a)<=cut for a in vals) else None
    choices=[]
    for p in main:
        m=sum(p[0]<abs(a)<=cut for a in vals)
        cc=[p]
        if m:
            assert optional is not None and optional[0]>p[0]
            cc.append((optional[0],min(p[1],optional[1]),m))
        choices.append(cc)
    circles=min(choices,key=lambda u:sum(float(z[0])**N*z[2]/float(z[1])**2 for z in u))
    heads=[]
    for i,a in enumerate(vals):
        if abs(a)<=cut:continue
        width=min([abs(a)-Q]+[abs(a-b) for j,b in enumerate(vals) if j!=i])
        radius=F(min(width/2,(abs(a)-circles[-1][0])*F(9,10))*10**7//1,10**7)
        assert radius>0 and abs(a)-radius>circles[-1][0]
        M=resolvent(abs(a)-radius,radius)
        assert M*EPS<1
        heads.append(dict(index=i,center=a,radius=radius,M=ceil(M/(1-M*EPS))))
    return dict(heads=heads,circles=circles,
                error=[sum(bound(z,mult)[k] for z in circles) for k in range(3)])

def main():
    a=json.loads((HERE/"blocks.json").read_text())
    assert max(map(F,a["tensor"]["channel_norms"]))<F("1.5")
    out={}
    for key,row in a["blocks"].items():
        result=split(row)
        out[key]=result
        print(key,'heads',len(result["heads"]),'radii',[float(p[0]) for p in result["circles"]],
              'error2',float(result["error"][2]),'resolvents',[u["M"] for u in result["heads"]])
    print("total",sum(len(x["heads"]) for x in out.values()),float(sum(x["error"][2] for x in out.values())))
    if "--record" in sys.argv:jwrite(HERE/"contours.json",out)

if __name__=="__main__":main()
