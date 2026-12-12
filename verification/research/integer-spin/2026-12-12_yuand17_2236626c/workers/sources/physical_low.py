"""Certify all 22 frozen low physical tables by an absolute norm comparison.

Standard Python. Inclusion-exclusion of unmarked bonds, conversion to
orthonormal coordinates, and Gram completion for the unwanted entries
of the compressed map. No producer or numerical-library code is used.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import comb,factorial,isqrt,prod
from functools import cache
from hashlib import sha256
from pathlib import Path
from itertools import product
import json,time,sys
assert __debug__
FILE=Path(__file__).resolve().parents[1]/"energy"/"frozen_tables4.json"
SHA="c83c73a8b8c3b894e06caa7e6f881cd7006f2c3df2408624d387cd27af6e71b2"
G=1<<110
D=10**14
K=476124819623059
A=1<<165
T0=time.monotonic()
def read():
    raw=FILE.read_bytes()
    assert sha256(raw).hexdigest()==SHA
    obj=json.loads(raw)
    assert set(obj)=={f"{q}{l}{k}" for k in range(1,5) for l in range(1,k+1)
                     for q in (("pair","left","right") if k<=3 else ("pair",))}
    return obj

def grid(x):
    n=F(x)*G
    assert n.denominator==1
    return n.numerator
def wing(levels,rev=False):
    path={():{0:1}}
    charges=[0]
    for a,b,z in levels:
        assert a==len(charges) and max(a,b)<=33
        labels=defaultdict(set)
        shifts=[None]*b
        targets=defaultdict(list)
        for i,m,j,c in z:
            assert 0<=i<a and 0<=j<b and 0<=m<25
            assert m not in labels[i,j]
            labels[i,j].add(m)
            v=charges[i]+m%5-m//5
            assert shifts[j] is None or shifts[j]==v
            shifts[j]=v
            assert 10*abs(grid(c))<=11*G
            targets[i].append((m,j,grid(c)))
        assert None not in shifts and all(1<=len(y)<=5 for y in labels.values())
        q={}
        for word,head in path.items():
            for i,x in head.items():
                for m,j,c in targets[i]:
                    h=word+(m,) if not rev else (m,)+word
                    u=q.setdefault(h,{})
                    u[j]=u.get(j,0)+x*c
        path={h:{j:c for j,c in u.items() if c} for h,u in q.items() if any(u.values())}
        charges=shifts
    return path,charges
def gram(rows,n):
    g=[[0]*n for _ in range(n)]
    for x in rows.values():
        for i,u in x.items():
            for j,v in x.items():g[i][j]+=u*v
    return g

class Approx:
    def __init__(self,name,p):
        a,b,c=p
        self.name=name
        n=len(a)+len(b)
        assert n==int(name[-2])+1
        self.n=n
        if name.startswith("left"):assert not b
        if name.startswith("right"):assert not a
        L,l=wing(a)
        R,r=wing(b,True)
        cmap=defaultdict(dict)
        for i,j,t in c:
            assert l[i]+r[j]==0 and j not in cmap[i]
            cmap[i][j]=grid(t)
        self.s=len(a)
        self.g=G**(n+1)
        self.R=R
        self.L={}
        for key,row in L.items():
            z={}
            for i,v in row.items():
                for j,g in cmap[i].items():z[j]=z.get(j,0)+v*g
            self.L[key]=z
        H=gram(self.L,len(r));J=gram(self.R,len(r))
        self.exact=sum(u*v for h,j in zip(H,J) for u,v in zip(h,j))
        self.cross=0
    def add(self,w,v):
        a=self.L.get(w[:self.s]);b=self.R.get(w[self.s:])
        if a and b:self.cross+=v*sum(x*a.get(i,0) for i,x in b.items())
    def bound(self,T):
        val=T*self.g**2-2*self.cross*A*self.g+self.exact*A*A
        assert val>=0
        er=F(isqrt(val)+1,A*self.g)+F(5**self.n,A)
        assert er<F("1.654e-28"),(self.name,float(er))
        print(self.name,"HS discrepancy below",str(-(-er*10**34//1)),"times 1e-34")

def target(l,tables):
    n=l+1;sz=5**n
    states=list(product(range(5),repeat=n))
    weight=[prod(comb(4,m) for m in x) for x in states]
    pairs=[[x for x in tables[k]] for k in range(l,5)]
    step=[]
    offsets=[4*5**(n-2-i) for i in range(l)]
    for idx,w in enumerate(states):
        local=[]
        for a,b,o in zip(w,w[1:],offsets):
            terms=[(idx,K+D*(a-2)*(b-2))]
            if a<4 and b:terms.append((idx+o,(D//2)*(4-a)*b))
            if b<4 and a:terms.append((idx-o,(D//2)*(4-b)*a))
            local.append(terms)
        step.append(local)
    total=[0]*5;count=[0]*5
    den=[D**k*factorial(k) for k in range(5)]
    marks=range(1,1<<l)
    # Powers of each allowed-bond sum use a single matrix multiplication
    # with a pre-added diagonal. No word occupancies or ordering masks.
    support={}
    for mask in marks:
        q=[]
        for local in step:
            edge=defaultdict(int)
            for i,items in enumerate(local):
                if mask>>i&1:
                    for j,z in items:edge[j]+=z
            q.append(list(edge.items()))
        support[mask]=q
    for i,w in enumerate(states):
        if i%64==0:assert time.monotonic()-T0<180
        out=[defaultdict(int) for k in range(5)]
        for m in marks:
            r={i:1}
            sign=(-1)**(l-m.bit_count())
            for k in range(1,5):
                q=defaultdict(int)
                for a,v in r.items():
                    for b,u in support[m][a]:q[b]+=v*u
                r=q
                if k>=l:
                    for a,v in q.items():out[k][a]+=sign*v
        for k in range(l,5):
            for j,x in out[k].items():
                if not x:continue
                # O_ji=x/den[k] times sqrt(weight[i]/weight[j]).
                v=isqrt((A*x)**2*weight[i]//(weight[j]*den[k]**2))
                if x<0:v=-v
                key=tuple(5*u+t for u,t in zip(w,states[j]))
                for obj in pairs[k-l]:obj.add(key,v)
                count[k]+=1
                total[k]+=v*v
    for k in range(l,5):
        print("physical",l,k,"entries",count[k])
        for obj in pairs[k-l]:obj.bound(total[k])
    print("checked length",n,"seconds",round(time.monotonic()-T0,3),flush=True)

def main():
    raw=read()
    for l in range(1,5):
        rows={k:[Approx(h,r) for h,r in raw.items() if h.endswith(f"{l}{k}")] for k in range(l,5)}
        target(l,rows)
    print("All 22 maps accepted")
if __name__=="__main__":main()
