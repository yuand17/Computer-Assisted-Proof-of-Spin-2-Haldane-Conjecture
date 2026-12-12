"""Ordinary recurrence using explicit rational handoffs and integer root tests."""
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
import sys
if not __debug__:
    raise RuntimeError("enable assertions")
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"review"))
from scalar_recheck import root,exp

S=10**15
def floor(x):
    return F((x*S)//1,S)
def ceiling(x):
    return -floor(-x)
def P(q):
    return (1+q*q/3)/(1+q)**2

def inverse(p,h=F(1)):
    assert 0<p<=1 and 0<h<=1
    # Smallest grid upper on the positive monotone branch.
    mult=p>=P(3*h)
    if mult:assert p>F(1,4)
    def ok(i):
        x=F(i,S)
        return 1+x*(x/3 if mult else h)<=p*(1+x)**2
    l=0;r=3*S if mult else 10*S
    assert ok(r)
    while r-l>1:
        m=(l+r)//2
        if ok(m):r=m
        else:l=m
    assert ok(r)
    x=F(r,S)
    return x,x/3 if mult else h

def interp(p,j,h=F(1),cross=False):
    x,g=inverse(p,h)
    assert 1<j<=2 and x>0 and g>0
    top=1+x*root(g,2*j-1)[0]
    den=root(1+x*g,j)[1] if cross else (1+x*root(g,j-1)[1])**2
    return floor(top/den)

def stretch(p,s,j,h=F(1)):
    return floor(root(p,j)[0]*interp(s,j,h,True))

def run(row,cost):
    n,D,v,d,tau,B,w,V,p,s=row
    d*=F(1,10**6)
    # Direct test uses unnormalized anchor. Pass coefficient checked separately.
    M=exp(tau*d)*(1+v*exp(F(-2*tau,n)))**2-1
    assert 0<M and M*exp(F(tau,n))<V
    pp=1/(1+M*exp(F(tau-B,n)))**2
    ss=1/(exp(2*B*d)*(1+v*exp(F(-4*B,n)))**2)
    assert p<pp and s<ss and n<w<=2*n and n%2==w%2==0
    print("branch",n,"V,p,s slack in 1e-6",
          *[int(x*10**6) for x in (V-M*exp(F(tau,n)),pp-p,ss-s)],flush=True)
    j=F(w,n)
    p,s=stretch(p,s,j),interp(s,j)
    z=F(B,w)
    h=exp(-z)
    assert w<cost
    for i in range(700):
        if w>=2000 and min(p,s)>=P(F(1,1000)):
            print("terminal",n,i,w,"time upper",int(z*w)+1,"limit",7*cost,flush=True)
            assert z*w<7*cost
            return
        W=2*((101*w+100)//200)
        assert w<W<=2*w
        j=F(W,w)
        X=stretch(p,s,j)
        Y=stretch(s,p,j,h)
        if W>=cost:
            # All even widths in [2w,2W] covered at the old time z*w.
            assert X>P(3/exp(z*w/cost))
        p,s=interp(X,j,exp(-z/j)),interp(Y,j)
        w=W
    raise AssertionError("no terminal")

def main(capacity):
    # New parameters, independent of the earlier unrounded recurrence.
    table=[
       (312,261,96,392,966,1210,452,"24.11",".445",".387"),
       (624,130,"24.11",210,1528,2184,838,"10.65",".572",".399"),
       (1248,50,"10.65",100,2596,4114,1632,"6.12",".664",".438")]
    t=448
    x=F(".00132")
    r=exp(t*x)*(1+(F("67.3")*exp(-8*x)-1)*exp(F(8-t,112)))
    assert root(r,F(312,224))[1]*exp(-t*F(".000261"))<1+96/exp(F(2*t,312))
    assert F(1,1000)*exp(F("8.001")+root(F(1,1000),F(3,4))[1]/2)<3
    m,A,coef=312,261,96
    for row in table:
        n,D,v,d,tau,B,w,V,p,s=row
        assert (m,A,coef)==(n,D,F(v)) and 0<d<=2*A and t<=tau<=B
        run((n,D,F(v),d,tau,B,w,F(V),F(p),F(s)),capacity)
        m,A,coef,t=2*n,2*D-d,F(V),tau
    assert m==2496 and A==0
    print("all cases: gap > 1 /",capacity,flush=True)

if __name__=="__main__":
    main(int(sys.argv[1]) if len(sys.argv)>1 else 6200)
