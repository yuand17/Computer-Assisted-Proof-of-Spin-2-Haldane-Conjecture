"""Independent scalar proof from four finite inequalities, using only integers.

A fixed grid, five nested square roots and binomial series replace both
floating power proposals and log-exp evaluations of rational powers. No
matrix, charge spectrum, archived iteration values or code imports.
"""
from fractions import Fraction as Q
from math import isqrt
from functools import lru_cache
import os,sys
if not __debug__:raise RuntimeError("enable checks")
B=10**22

def down(x):
    return Q((x*B)//1,B)

def up(x):
    return -down(-x)

@lru_cache(None)
def exp_upper(x):
    """Positive Taylor terms on [0,1], then reciprocal and squaring."""
    x=Q(x)
    a=abs(x)
    k=0
    while a>1:
        a/=2
        k+=1
    s=u=Q(1)
    for i in range(1,28):
        u*=a/i
        s+=u
    v=up(1/s if x<0 else s+u*a/14)
    for _ in range(k):
        v=up(v*v)
    return v

def below_one(x,b):
    # 0<b<1. Bound 1-(1-h)^b, all its coefficients are nonnegative.
    assert 0<x<=1 and 0<b<1
    # Keep the error of the fifth square root separate.
    if x==1:return Q(1),Q(1)
    l,h=(x*B)//1,-((-x*B)//1)
    for _ in range(5):
        l,h=isqrt(l*B),1+isqrt(h*B-1)
    assert B//2<=l<=h<=B
    r,s=B-h,B-l
    a,d=b.numerator,b.denominator
    u,v=a*r//d,-((-a*s)//d)
    low,high=u,v
    for i in range(1,64):
        denom=B*d*(i+1)
        u=u*r*(i*d-a)//denom
        v=-((-v*s*(i*d-a))//denom)
        low+=u
        high+=v
    # The rest is at most one additional copy of the last term.
    lo,hi=B-high-v,B-low
    assert 0<lo<=hi<=B
    for _ in range(5):
        lo,hi=lo*lo//B,-((-hi*hi)//B)
    return Q(lo,B),Q(hi,B)

def power(x,j,upper=False):
    assert x>0 and j>0
    if x>1:return 1/power(1/x,j,not upper)
    n=int(j)
    r=j-n
    return x**n*(below_one(x,r)[upper] if r else 1)

def P(u):
    return (1+u*u/3)/(1+u)**2

def model(p,h=Q(1)):
    """Invert the tighter applicable tail constraint without a root formula."""
    assert 0<p<1 and 0<h<=1
    multi=p>=P(3*h)
    if multi:assert p>Q(1,4)
    else:assert h<1
    # Test the sign at each grid point with integers only.
    n,d=p.numerator,p.denominator
    a,b=h.numerator,h.denominator
    def accept(i):
        if multi:return 3*n*(B+i)**2>=d*(3*B**2+i*i)
        return b*n*(B+i)**2>=d*B*(B*b+i*a)
    l,r=0,(3 if multi else 16)*B
    assert not accept(l) and accept(r)
    while r-l>1:
        m=(r+l)//2
        if accept(m):r=m
        else:l=m
    u=Q(r,B)
    g=u/3 if multi else h
    assert p*(1+u)**2>=1+u*g and 0<g<=1
    return u,g

def transport(z,j,*,cross):
    assert 1<j<=2
    u,g=z
    num=1+u*power(g,2*j-1)
    den=power(1+u*g,j,True) if cross else (1+u*power(g,j-1,True))**2
    return down(num/den)

def branch(w,p,s,b,w0,C):
    assert 0<w<w0<=2*w and w%2==w0%2==0 and w0<C
    j=Q(w0,w)
    p,s=down(power(p,j)*transport(model(s),j,cross=True)),transport(model(s),j,cross=False)
    w=w0
    alpha=Q(b,w)
    slack=Q(1)
    covered=0
    for it in range(701):
        if w>=2000 and min(p,s)>=P(Q(1,1000)):
            assert alpha*w<7*C and covered
            print("steps",it,"terminal",w,"time",alpha*w,"prefix comparisons",covered,
                  "min purity slack units 1e-9",(10**9*slack)//1)
            return
        # Round to nearest even, up at ties.
        W=2*((101*w+100)//200)
        j=Q(W,w)
        X=down(power(p,j)*transport(model(s),j,cross=True))
        Y=down(power(s,j)*transport(model(p,exp_upper(-alpha)),j,cross=True))
        if W>=C:
            gap=X-P(3/exp_upper(alpha*w/C))
            assert gap>0
            slack=min(slack,gap)
            covered+=1
        p=transport(model(X,exp_upper(-alpha/j)),j,cross=False)
        s=transport(model(Y),j,cross=False)
        w=W
    raise AssertionError("terminal cutoff not reached")

def main():
    print("PID",os.getpid(),"Python",sys.version.split()[0],"grid",B)
    # Only physical energy and pressure assumptions of the chosen route.
    M=Q(1,10**6)
    A=1320*M
    D=261*M
    v=Q(96)
    first=exp_upper(448*A)*(1+(Q("67.3")*exp_upper(-8*A)-1)*exp_upper(Q(-440,112)))
    assert first>1
    assert power(first,Q(39,28),True)*exp_upper(-448*D)<1+v/exp_upper(Q(896,312))
    t=Q(1,1000)
    assert t*exp_upper(Q("8.001")+power(t,Q(3,4),True)/2)<3
    rows=((392,966,1210,452,24110,445,387),
          (210,1528,2184,838,10650,572,399),
          (100,2596,4114,1632,6120,664,438))
    n=312
    last=448
    for drop,tau,b,w1,v1,p0,s0 in rows:
        d=drop*M
        assert 0<d<=2*D and last<=tau<b
        p,s,V=[Q(z,1000) for z in (p0,s0,v1)]
        c=exp_upper(tau*d)*(1+v*exp_upper(Q(-2*tau,n)))**2-1
        margins=(V-c*exp_upper(Q(tau,n)),
                 (1+c*exp_upper(Q(tau-b,n)))**(-2)-p,
                 exp_upper(2*b*d)**(-1)*(1+v*exp_upper(Q(-4*b,n)))**(-2)-s)
        assert c>0 and min(margins)>0
        print("parent",n,"initial slack units 1e-6",*[int(z*10**6) for z in margins])
        branch(n,p,s,b,w1,6200)
        n,D,v,last=2*n,2*D-d,V,tau
    assert D==0 and n==2496
    print("PASS conditional rate > J/6200 with final a_2496 >= 0")
if __name__=="__main__":main()
