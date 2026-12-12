"""Ordinary power-sum proof. No optimization, no external numerical library.
Inputs are stated and verified in PLAIN.md. Only checks/directed.py is imported.
"""
from fractions import Fraction as F
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"checks"))
from directed import D,U,hi,lo,expup,expI,out
if not __debug__:
    raise RuntimeError("enable assertions")

def pair(p,g=F(1)):
    """All estimates are from upper inverses and rational ratio caps."""
    assert 0<p<=1 and 0<g<=1
    if p*(1+3*g)**2>=1+3*g*g:
        assert p>F(1,4)
        u=hi((1-p)/(p+D((4*p-1)/3,F(1,2))))
        g=u/3
    else:
        assert g<1
        u=hi((g-2*p+U(g*g+4*p*(1-g),F(1,2)))/(2*p))
    assert 0<=g<=1 and u>=0 and 1+g*u<=p*(1+u)**2
    return u,g

def cross(z,j):
    u,g=z
    return lo((1+u*D(g,2*j-1))/U(1+u*g,j))

def own(z,j):
    u,g=z
    return lo((1+u*D(g,2*j-1))/(1+u*U(g,j-1))**2)

def direct(n,b,w,p,s,step):
    assert n%2==w%2==0 and n<w<=2*n
    j=F(w,n)
    Z=pair(s)
    p,s=lo(D(p,j)*cross(Z,j)),own(Z,j)
    z=F(b,w)
    g=expup(-z)
    for i in range(501):
        if w>=2000 and min(p,s)*363>=301:  # P(.1)=301/363
            cost=max(F(w),z*w*10/23)
            return i,w,z*w,cost
        h=2*((w*(1+step)+1)//2)
        assert w<h<=2*w
        j=F(h,w)
        x=lo(D(p,j)*cross(pair(s),j))
        y=lo(D(s,j)*cross(pair(p,g),j))
        p,s=own(pair(x,expup(-z/j)),j),own(pair(y),j)
        w=h
    raise AssertionError("no certified terminal width")

def proof(n,A,v,start,rows,step=F(".02"),warm=F("67.3"),x224=F(".00132"),time=8):
    a=F(A,10**6)
    assert n%2==0 and n>224 and start>time and 1<warm and x224>0
    first=hi(expup(start*x224)*(1+(warm*expup(-time*x224)-1)*expup(F(time-start,112))))
    score=hi((U(first,F(n,224))*expup(-start*a)-1)*expup(F(2*start,n)))
    print("inputs",n,A,warm,x224,v,step,"v upper",out(score,8))
    assert 0<score<=v
    worst=F(0)
    for i,(drop,tau,b,w) in enumerate(rows):
        d=F(drop,10**6) if drop else 2*a
        assert start<=tau<=b and 0<d<=2*a
        parent=v
        v=hi(expup(F(tau,n))*(expup(tau*d)*(1+parent*expup(F(-2*tau,n)))**2-1))
        p=lo(1/(1+v*expup(F(-b,n)))**2)
        # p uses the new coefficient. s uses the parent pressure.
        s=lo(expI(-2*b*d)[0]/(1+parent*expup(F(-4*b,n)))**2)
        it,W,B,cost=direct(n,b,w,p,s,step)
        print("n",n,"d",d*10**6,"v_next",out(v,8),"p,s",out(p,6),out(s,6),
              "loops",it,"width",W,"time",out(B,4),"cost",out(cost,4),flush=True)
        worst=max(worst,cost)
        n,a,start=2*n,2*a-d,tau
        if a==0:
            assert i+1==len(rows)
            print("same aspect gap > 1 /",worst//1+1,"last sign",n,flush=True)
            return worst//1+1
    raise AssertionError("open energy alternative")

ROWS=((392,966,1210,452),(208,1528,2184,838),(0,2596,4114,1632))
if __name__=="__main__":
    proof(312,261,96,448,ROWS)
