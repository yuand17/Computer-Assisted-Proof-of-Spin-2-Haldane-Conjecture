"""Independent magnetic construction. All radicals use signed squares.
Tests the comparison formula across six integer virtual spins plus all
four-vector contractions through total spin 20, without floating arithmetic.
"""
from fractions import Fraction as F
from math import isqrt
from itertools import product
from functools import cache
from pathlib import Path
import json,os,sys,time

if not __debug__: raise RuntimeError("enable assertions")
def sq(v):return v*abs(v)
def root(v):
    assert v>=0
    if isinstance(v,int):
        a=isqrt(v);assert a*a==v
        return a
    return F(root(v.numerator),root(v.denominator))
def value(v):return root(v) if v>=0 else -root(-v)
def add(x,y):
    if not x:return y
    if not y:return x
    if abs(y)>abs(x):x,y=y,x
    a=abs(x)+abs(y)+2*value(x*y)
    assert a>=0
    return a if x>0 else -a
def total(seq):
    y=0
    for z in seq:y=add(y,z)
    return y
def down(i,m):return (i+m)*(i-m+1)
def valid(i,j,s):return abs(i-j)<=s<=i+j
@cache
def magnetic(i,j,s,m):
    """Signed squares of <i,q+m|Y_(ij;s,m)|j,q> for a unit tensor."""
    assert valid(i,j,s) and abs(m)<=s
    if m==s:
        z={-j:F(1)}
        for q in range(-j,i-s):
            z[q+1]=z[q]*F(down(i,q+s+1),down(j,q+1))
        g=sum(z.values())
        return {q:v/g for q,v in z.items()}
    z=magnetic(i,j,s,m+1)
    return {q:add(down(i,q+m+1)*z.get(q,0),-down(j,q)*z.get(q-1,0))/F(down(s,m+1))
            for q in range(-j,j+1) if abs(q+m)<=i}
@cache
def channel(s,i,j,k,l):
    """Signed-square angular weight with 1/sqrt(2i+1) already included."""
    assert valid(i,j,s) and valid(k,l,s) and valid(i,k,2) and valid(j,l,2)
    y=magnetic(i,j,s,s)
    w=magnetic(k,l,s,s)
    return total(c*y.get(q+h,0)*magnetic(i,k,2,h).get(q+s,0)*magnetic(j,l,2,h).get(q,0)
                 for q,c in w.items() for h in range(-2,3))/F(25)
@cache
def z(i,j,m):
    if abs(m)>min(i,j):return 0
    if i==j:return sq(m)
    return max(i,j)**2-m*m
@cache
def h(i,j,q,m):
    """Signed square of vector component q, from |j,m> to |i,m+q>."""
    if abs(m)>j or abs(m+q)>i:return 0
    if q==-1:return h(j,i,1,m-1)
    if q==0:return z(i,j,m)
    assert q==1
    # Derived from -[S_+,Z] rather than an independent phase choice.
    return add(-down(i,m+1)*z(i,j,m),down(j,m+1)*z(i,j,m+1))
@cache
def js(i,j,s,t):
    if s==t:return sq(F(i*(i+1)-j*(j+1),2*s*(s+1))) if s else 0
    w=max(s,t)
    return -F(((i+j+1)**2-w*w)*(w*w-(i-j)**2),4*w*w*(4*w*w-1))
def adj(s,t):return abs(s-t)<=1 and s+t>0
def factor(s,t):
    if s==t:return s*(s+1)
    return (s+1)*(2*s+3) if t>s else s*(2*s-1)
def loop(s,t,u,v,m):
    val=0
    for a,b in product(range(-1,2),repeat=2):
        c=h(s,t,a,m-a)*h(t,u,b,m-a-b)*h(u,v,-a,m-b)*h(v,s,-b,m)
        val+=value(c)*(1 if a else 2)*(1 if b else 2)
    return F(val,4)
def sandwich(s,t,u,v):
    # z-component evaluation of sum_a H^a_su H^z_uv H^a_vt / H^z_st.
    m=s if s==t else 0
    a=z(s,u,m)*z(u,v,m)*z(v,t,m)
    b=h(s,u,1,m-1)*z(u,v,m-1)*h(t,v,1,m-1)
    c=h(u,s,1,m)*z(u,v,m+1)*h(v,t,1,m)
    d=z(s,t,m)
    return value(F(a,d))+value(F(b,4*d))+value(F(c,4*d))

def check_spins(top):
    count=0
    for i,j in product(range(top+1),repeat=2):
        for t in range(abs(i-j),i+j+1):
            for m in range(-t,t+1):
                y=magnetic(i,j,t,m)
                assert sum(map(abs,y.values()))==1
                for q,a in y.items():
                    assert a==(-1)**(i+j+m)*magnetic(j,i,t,-m).get(q+m,0)
                for p in (0,1):
                    for s in range(max(abs(i-j),abs(m+p)),i+j+1):
                        x=magnetic(i,j,s,m+p)
                        if p==0:
                            a=total(c*sq(2*q+m)*x.get(q,0) for q,c in y.items())
                        else:
                            a=total(c*add(down(i,m+q+1)*x.get(q,0),down(j,q)*x.get(q-1,0)) for q,c in y.items())
                        want=4*h(s,t,p,m)*js(i,j,s,t) if adj(s,t) else 0
                        assert a==want,(i,j,s,t,m,p,a,want)
                        count+=1
    return count
def check_channel(top):
    # Only used for audit, not for the independent ring numbers.
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"review"))
    from small_moments import ang
    count=0
    for i,j,k,l in product(range(top+1),repeat=4):
        if not(valid(i,k,2) and valid(j,l,2)):continue
        for s in range(max(abs(i-j),abs(k-l)),min(i+j,k+l)+1):
            y=channel(s,i,j,k,l)
            c,v=ang(i,j,k,l,s)
            assert y==sq(c)*v*(1<<192)
            assert y==(-1)**(i+j+k+l)*channel(s,k,l,i,j)
            count+=1
    return count
def check_loops(top):
    count=0
    for s in range(top+1):
        for t in range(max(0,s-1),min(s+1,top)+1):
            if not adj(s,t):continue
            for m in range(-s,s+1):
                assert 2*factor(s,t)==sum((1 if a else 2)*abs(h(t,s,a,m)) for a in range(-1,2))
            for u in range(max(0,t-1),min(t+1,top)+1):
                for v in range(max(0,s-1),min(s+1,top)+1):
                    if not (adj(t,u) and adj(u,v) and adj(v,s)):continue
                    target=factor(s,t)*sandwich(t,s,u,v)
                    for m in range(-s,s+1):
                        assert loop(s,t,u,v,m)==target,(s,t,u,v,m,target)
                        count+=1
    return count
if __name__=="__main__":
    start=time.perf_counter()
    out={"pid":os.getpid(),"J_elements":check_spins(5),"T_elements":check_channel(5),
          "magnetic_loops_through_20":check_loops(20)}
    out["seconds"]=time.perf_counter()-start
    print(json.dumps(out,indent=2))
