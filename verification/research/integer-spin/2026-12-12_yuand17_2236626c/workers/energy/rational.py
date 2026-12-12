"""Independent rational accumulation of two-sided mode estimates."""
from fractions import Fraction as F
from math import ceil
from pathlib import Path
import json,sys
from core import HERE,up,jwrite
from contours import split,N

ONE=F(1)
K=F(27,2)
V=F(243,2)
W=F(243)
ET=F("5e-18")
EB=F("1e-16")
EVW=F("1e-14")
ED=F("1e-20")
ER=F("5e-16")
SCALE=10**32
def top(x):return up(F(x),SCALE)
def lower(x):return -top(-x)
def center(x):return F(round(x*SCALE),SCALE)

def assess(row,location,floor=F(".89")):
    # All scalars read as exact rationals. Decimal endpoints are widened
    # only at the stated grids. The direct measurements are dyadic.
    p={k:F(v) for k,v in row.items()}
    a=p['ytx']/p['d']
    h=abs(a-F(location["center"]))
    s=F(location["radius"]);M=F(location["M"])
    assert h<s/100 and F(".845")<=floor<abs(a)<F("1.01")
    assert p["nx"]>F(".991") and p["ny"]>F(".991")
    assert p["nx"]<F("1.009") and p["ny"]<F("1.009")
    d=p['d']
    assert F(".95")<d<F("1.05")
    norm=F("1.01")
    ex,ey=p["rx"]+ET,p["ry"]+ET
    dx=top(s*M*ex/(s-h))
    dy=top(s*M*ey/(s-h))
    assert max(dx,dy)<F(".00001")
    da=top(min(s*M*ex/(F(".99")-dx),s*M*ey/(F(".99")-dy)))
    dd=top(dx*dy+ED)
    assert da+h<s
    red=top(s*M/(s-h-da))
    min_a=abs(a)-da
    min_d=d-dd
    b=p['ybx']/(a*d)
    assert abs(b)<1
    num1=2*EB + dy*(p["nbx"]+EB)+dx*(p["nby"]+EB)+K*dx*dy
    db=top((num1+abs(b)*(da*d+(abs(a)+da)*dd))/(min_a*min_d))
    e1=da/min_a**2
    e2=2*da/min_a**3
    f0=K/abs(a)+abs(b)
    c0=V/(2*abs(a))+(W/2+K*abs(b))/a**2
    df=top(K*e1+db)
    dc=top(V*e1/2+W*e2/2+K*(db/min_a**2+abs(b)*e2))
    nu=p['nu']+ED;nv=p['nv']+ED
    assert max(nu,nv)<100
    ru=top(p["ru"]+ER+df*(norm+dx)+f0*dx+da*nu)
    rv=top(p["rv"]+ER+df*(norm+dy)+f0*dy+da*nv)
    # Approximate numerator with two independently solved response vectors.
    c=(p["v"]/(2*a)+p["w"]/(2*a*a)-b*p['ybx']/a**2+
       p["byu"]/a-b*p["yu"]+
       p["vbx"]/a-b*p["vx"]-a*p["vu"]+p["vtu"])/d
    numerical=2*EVW+(nu+nv)*F("6e-16")
    errc=dc*(norm+dy)*(norm+dx)+c0*(norm*(dx+dy)+dx*dy)
    erru=nu*(df*(norm+dy)+f0*dy)+nv*(df*(norm+dx)+f0*dx)+nu*nv*da
    dc2=top((numerical+errc+erru+red*ru*rv+abs(c)*dd)/min_d)
    # Bound the final normalized mode trace by rational balls.
    out=[(center(z),top(e+F(1,SCALE))) for z,e in ((a,da),(b,db),(c,dc2))]
    return dict(jet=out,projection=(dx,dy),responses=(ru,rv),inverse=red,
                second_numerator_error=[top(z) for z in (numerical,errc,erru,red*ru*rv)])

def plus(x,y):
    return (x[0]+y[0],x[1]+y[1])
def mul(x,y):
    a,b=x;c,d=y
    return a*c,abs(a)*d+abs(c)*b+b*d
def pw(x,k):
    # Direct rational ball power, no cancellation.
    a,b=x
    return a**k,(abs(a)+b)**k-abs(a)**k
def interval(x):return lower(x[0]-x[1]),top(x[0]+x[1])
def contribution(jet,mult,n=N):
    a,b,c=jet
    q=[pw(a,n),mul((n,0),mul(pw(a,n-1),b)),
       plus(mul((n*(n-1),0),mul(pw(a,n-2),pw(b,2))),
            mul((2*n,0),mul(pw(a,n-1),c)))]
    return [interval(mul((mult,0),z)) for z in q]

def accumulate(base,inc):return [(u+a,v+b) for (u,v),(a,b) in zip(base,inc)]
def main():
    blocks=json.loads((HERE/"blocks.json").read_text())["blocks"]
    jets=json.loads((HERE/"jets.json").read_text())["records"]
    assert len(blocks)==42
    total=[(F(0),F(0))]*3
    dim=0;accounted=0;out={};tails=[(F(0),F(0))]*3
    for key,block in blocks.items():
        j,p=map(int,key.split(":"))
        assert block['J']==j and block['parity']==p
        dim+=(2*j+1)*block["n"]
        result=split(block)
        values=[(-e,e) for e in result["error"]]
        tails=accumulate(tails,values)
        for loc in result["heads"]:
            name=key+":"+str(loc["index"])
            row=jets[name]
            assert row["sha"]==block["sha"]
            a=assess(row["measured"],loc)
            z=contribution(a["jet"],2*j+1)
            out[name]=dict(**a,contribution=z)
            values=accumulate(values,z)
            accounted+=1
        total=accumulate(total,values)
        if j<4:print(key,[(float(a),float(b)) for a,b in values])
    assert dim==1573**2 and len(jets)==accounted
    (zl,zu),(ml,mu),(ul,uu)=total
    assert zl>0 and mu<0 and ul>0
    mean=(lower(ml/zl),top(mu/zu))
    raw=(lower(ul/zu),top(uu/zl))
    variance=(lower(raw[0]-mean[0]**2),top(raw[1]-mean[1]**2))
    target=dict(entries=out,tail=tails,total=total,mean=mean,raw=raw,variance=variance)
    for k in ("mean","raw","variance"):print(k,float(target[k][0]),float(target[k][1]))
    if "--record" in sys.argv:jwrite(HERE/"certified.json",target)

if __name__=="__main__":main()
