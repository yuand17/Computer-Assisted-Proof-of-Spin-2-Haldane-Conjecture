"""Independent fixed-column physical checks of compressed degree 5,6 tiles.

One bounded Python thread. No modules imported from the tile producer.
All matrix elements of selected columns, including conservation-forced
zeros, are compared in integer arithmetic. This is a control, not proof
of equality of untested columns.
"""
import json
from pathlib import Path
from fractions import Fraction as R
from math import factorial,prod,comb
from itertools import product
from hashlib import sha256
from time import perf_counter
from collections import defaultdict
if not __debug__:raise RuntimeError("enable assertions")
ROOT=Path(__file__).resolve().parent.parent/"energy"
B=1<<110
K=R("4.76124819623059")
L=2*K.denominator
DIGEST="d059fb13eb61fd8f76650d8d6e68041235725fc7bd06263985f3a0c0e7fd784a"

def steps(word,i):
    a,b=word[i:i+2]
    yield word,L*(a-2)*(b-2)+2*K.numerator
    if b and a<4:
        yield word[:i]+(a+1,b-1)+word[i+2:],(a+1)*(5-b)*(L//2)
    if a and b<4:
        yield word[:i]+(a-1,b+1)+word[i+2:],(5-a)*(b+1)*(L//2)

def exact_column(word,k):
    # Use the opposite binomial similarity. Count each run by the
    # set of bond indices still missing, starting at the full set.
    count=len(word)-1
    remain=frozenset(range(count))
    a={(word,remain):1}
    for todo in reversed(range(k)):
        z=defaultdict(int)
        for (s,r),coef in a.items():
            for i in (r if len(r)>todo else range(count)):
                m=r-{i}
                for dest,x in steps(s,i):
                    z[dest,m]+=x*coef
        a=z
    return {s:x for (s,r),x in a.items() if not r and x}

def mant(z):
    v=R(z)*B
    assert v.denominator==1
    return v.numerator

def collect(table):
    q=[0];parsed=[]
    for n,m,rows in table:
        assert n==len(q) and 1<=m<=200
        used=set();charge=[None]*m
        links=defaultdict(list)
        for i,s,j,z in rows:
            c=mant(z)
            assert 0<=i<n and 0<=s<25 and 0<=j<m and abs(c)*10<=11*B
            assert (i,s,j) not in used
            used.add((i,s,j))
            a,b=divmod(s,5)
            h=q[i]+b-a
            assert charge[j] in (None,h)
            charge[j]=h
            links[i,a].append((j,b,c))
        assert None not in charge
        q=charge;parsed.append(links)
    return parsed,q

def wings(word,links):
    v={():{0:(1,0)}}
    for a,k in zip(word,links,strict=True):
        y={}
        for w,row in v.items():
            for i,(u,e) in row.items():
                for j,b,c in k[i,a]:
                    out=y.setdefault(w+(b,),{})
                    old,f=out.get(j,(0,0))
                    out[j]=old+u*c,f+abs(u)+e*(abs(c)+1)
        v=y
    return v

def make(table):
    L,R,middle=table
    l,ql=collect(L);r,qr=collect(R)
    mid=defaultdict(dict)
    for i,j,z in middle:
        assert 0<=i<len(ql) and 0<=j<len(qr) and ql[i]+qr[j]==0
        c=mant(z)
        assert j not in mid[i]
        mid[i][j]=c
    return l,r,mid

def vec(s):
    return prod(comb(4,x) for x in s)

def tile(k,word,guard):
    left,right,mid=guard
    x=wings(word[:len(left)],left)
    y=wings(word[len(left):][::-1],right)
    exact=exact_column(word,k)
    count=len(exact)
    active=0
    factor=vec(word)*(factorial(k)*L**k)**2
    scale=B**(2*(len(word)+1))
    for head,coeffs in x.items():
        h={}
        for i,(a,b) in coeffs.items():
            for j,c in mid[i].items():
                u,v=h.get(j,(0,0))
                h[j]=u+a*c,v+abs(a)+b*(abs(c)+1)
        for tail,vals in y.items():
            e=d=0
            for j,(a,b) in vals.items():
                if j not in h:continue
                u,v=h[j]
                e+=a*u;d+=b*abs(u)+v*(abs(a)+b)
            if not d and not e:continue
            active+=1
            w=head+tail[::-1]
            z=exact.pop(w,0)
            if z==0:assert -d<=e<=d
            else:
                if z<0:e=-e
                target=z*z*vec(w)*scale
                assert e+d>0 and max(e-d,0)**2*factor<=target<=(e+d)**2*factor
    assert not exact
    return count,active

def main():
    start=perf_counter()
    src={f"split{l}{k}.json":json.loads((ROOT/f"split{l}{k}.json").read_text())
         for k in (5,6) for l in range(1,k+1)}
    assert sha256(json.dumps(src,sort_keys=True,separators=(",",":")).encode()).hexdigest()==DIGEST
    total=nonzero=covered=0
    for k in (5,6):
        for l in range(1,k+1):
            table=src[f"split{l}{k}.json"]
            op=make(table)
            n=1+l
            assert len(op[0])+len(op[1])==n
            words=sorted({tuple(s[:n]) for s in (
              [2]*7,[0,4,0,4,0,4,0],[3,2,1,4,2,0,2],[4,1,3,3,0,4,2],
              [0,1,1,0,0,2,3],[2,1,4,0,2,4,1],[1,0,2,3,3,1,3])})
            cnt=live=0
            for x in words:
                a,b=tile(k,x,op)
                cnt+=a;live+=b
            print(l,k,len(words),cnt,live,round(perf_counter()-start,3),flush=True)
            nonzero+=cnt;total+=len(words)*5**n;covered+=len(words)
    print("columns",covered,"tested entries",total,"nonzero",nonzero)
if __name__=="__main__":main()
