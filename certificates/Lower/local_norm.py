"""Positive-map tests for both the exact G trial and the 128-bit W trial.

Input files: trial_further.json and frozen_gauge.json.  No model imports.
All maps checked by integer inequalities. Floating point is used solely to
choose positive witnesses and congruence matrices.
"""
from fractions import Fraction as F
from collections import Counter,defaultdict
from itertools import product
from math import comb,isqrt,lcm,gcd
from hashlib import sha256
from pathlib import Path
from time import monotonic
import sys,json,resource,os
import numpy as np
if not __debug__:
    raise RuntimeError("asserts required")
if os.environ.get("OPENBLAS_NUM_THREADS")!="1":
    raise RuntimeError("use one BLAS thread")
T0=monotonic()
SOURCE="e432b20167c44f83d088d93ac1e130a4b10c662466cfe6de411f443cfd873be4"
GAUGE="0627a419935588d887bd87e810b67f45f3957be07f0fd4926d852152a2454426"
LEGS="fd3911258c368e761263cfd929bdee9ee79d534495321c91e4ced1749e307945"
K=F("4.76124819623059")
D0,DG,DW,DY=10**16,1<<120,1<<128,1<<157
J=range(11)
def log(*msg):
    print(f"[{monotonic()-T0:7.3f}s]",*msg,flush=True)
def fetch(path,digest):
    raw=Path(path).read_bytes()
    assert sha256(raw).hexdigest()==digest
    return json.loads(raw)
def weight(j,q):
    assert -j<=q<=j
    return comb(2*j,j+q)
def primitive(v):
    den=lcm(*(x.denominator for x in v.values()))
    ints={k:int(t*den) for k,t in v.items()}
    f=gcd(*ints.values())
    assert f>0
    return {k:x//f for k,x in ints.items() if x}

def raw_legs(path):
    data=fetch(path,SOURCE)
    spin=data["virtual_spins"]
    d=Counter(spin)
    assert sorted(d)==list(J) and sum((2*j+1)*d[j] for j in J)==1573
    assert spin==sorted(spin) and max(d.values())<=43
    M={(j,k):np.zeros((d[j],d[k]),dtype=object)
       for j,k in product(J,repeat=2) if abs(j-k)<=2<=j+k}
    params=iter(map(int,data["integer_parameters"]))
    ids=[(j,i) for j in J for i in range(d[j])]
    for j,x in ids:
        for k,y in ids:
            if (j,k) in M: M[j,k][x,y]=next(params)
    assert next(params,None) is None and len(M)==46
    return d,M

def virtual(j,k):
    # Binomial gauge g_j X g_k^{-1}; highest component in closed form.
    y={(2,a-k):F(comb(j+k-2,a),comb(2*k,a)) for a in range(j+k-1)}
    for m in (2,1,0,-1):
        for q in range(-k,k+1):
            if abs(q+m-1)<=j:
                y[m-1,q]=F((j+m+q)*y.get((m,q),0)
                            -(k+q)*y.get((m,q-1),0),2+m)
    z=primitive(y)
    assert z[2,-k]>0
    # Also verify the raising relation directly everywhere, including zeros.
    for m,q in product(range(-2,3),range(-k,k+1)):
        if abs(q+m+1)<=j:
            assert (j-q-m)*z.get((m,q),0)-(k-q)*z.get((m,q+1),0)==(2-m)*z.get((m+1,q),0)
    rows=[0]*(2*j+1)
    for (m,q),v in z.items():
        rows[j+q+m]+=v*v*weight(2,m)*weight(k,q)
    c=rows[0]
    assert 0<c<2**30 and all(y==weight(j,h-j)*c for h,y in enumerate(rows))
    return z,c

def physical():
    # For each (s,m), v_ab times sqrt(C(4,a) C(4,b)) is an eigenvector
    # of the physical bond. Construct it by highest weight and lowering,
    # then verify every coordinate against the original spin-two action.
    out=defaultdict(list)
    def wt(a,b): return comb(4,a)*comb(4,b)
    for s in range(5):
        v={(s,4):F(1)}
        for a in range(s,4):
            b=4+s-a
            v[a+1,b-1]=-F(a+1,b)*v[a,b]
        for m in range(s,-s-1,-1):
            v=primitive(v)
            assert all(a+b==4+m for a,b in v)
            norm=sum(z*z*wt(a,b) for (a,b),z in v.items())
            for a,b in product(range(5),repeat=2):
                if a+b!=4+m: continue
                z=v.get((a,b),0)
                # Twice S.S in the reciprocal square-root binomial basis.
                got=(2*(a-2)*(b-2)*z+a*(4-b)*v.get((a-1,b+1),0)
                     +(4-a)*b*v.get((a+1,b-1),0))
                assert got==(s*(s+1)-12)*z
            for _,u,_ in out[m]:
                assert sum(z*u.get((a,b),0)*wt(a,b) for (a,b),z in v.items())==0
            out[m].append((s,v,norm))
            nxt=defaultdict(int)
            for (a,b),z in v.items():
                if a: nxt[a-1,b]+=(5-a)*z
                if b: nxt[a,b-1]+=(5-b)*z
            v=nxt
    assert sum(len(rows) for rows in out.values())==25
    return out

def build_angular(z,c):
    # Project all ordered pairs of physical letters. No polynomial bond
    # projector, single distinguished virtual row or numerical eigenbasis.
    eig=physical()
    gram={1:{},2:{}}
    checked=0
    for j,l in product(J,repeat=2):
        mids=[k for k in J if (j,k) in z and (k,l) in z]
        if not mids: continue
        count=len(mids)
        for h in range(-j,j+1):
            coeff=[np.zeros((count,count),dtype=object) for _ in range(5)]
            for q in range(-l,l+1):
                m=h-q
                for s,v,norm in eig.get(m,()):
                    col=[]
                    for k in mids:
                        value=0
                        for (a,b),u in v.items():
                            path=z[k,l].get((b-2,q),0)*z[j,k].get((a-2,q+b-2),0)
                            value+=u*weight(2,a-2)*weight(2,b-2)*path
                        col.append(value)
                    A=np.array(col,dtype=object)
                    coeff[s]+=np.outer(A,A)*F(weight(l,q),norm*weight(j,h))
            if h==-j:
                selected=coeff
                expected=[c[j,k]*c[k,l] for k in mids]
                assert np.array_equal(sum(coeff),np.diag(expected))
                for m in (1,2):
                    y=sum(abs(K+s*(s+1)//2-6)**m*Q for s,Q in enumerate(coeff))
                    assert np.array_equal(y,y.T)
                    gram[m][j,l]=[mids,y]
            else:
                assert all(np.array_equal(a,b) for a,b in zip(selected,coeff))
            checked+=1
    log("25 physical eigenvectors, two-site endpoint sectors",len(gram[1]),
        "magnetic rows checked individually",checked)
    return gram

def certified_legs(path,d,M,c):
    gauge=fetch(path,GAUGE)
    assert gauge["sha"]==SOURCE
    g={j:np.array(gauge["G"][str(j)],dtype=object) for j in J}
    inv={j:np.array(gauge["H"][str(j)],dtype=object) for j in J}
    e0={j:np.eye(d[j],dtype=object) for j in J}
    for j in J:
        for a in (g[j],inv[j]):
            assert a.shape==(d[j],d[j]) and all(type(x)==int for x in a.flat)
    # Rebuild W by the cubic geometric inverse correction I+E+E^2+E^3
    # where E=I-GH. It equals two Newton steps exactly, with no matrix
    # inverse or new floating-point estimate in this construction.
    D=DG**2
    hh={}
    for j in J:
        E=D*e0[j]-g[j]@inv[j]
        E2=E@E
        hh[j]=inv[j]@(D*e0[j]+E)@(D**2*e0[j]+E2)
        assert sum(t*t for t in (E2@E2).flat)*2**240 < D**8
        assert np.array_equal(g[j]@hh[j],D**4*e0[j]-E2@E2)
    W={}
    Wround={}
    for t,a in M.items():
        j,k=t
        num=g[j]@a@hh[k]
        den=D0*D**4
        assert c[t]*sum(y*y for y in num.flat)<64**2*den**2
        def scaled(x):
            y=isqrt(x*x*c[t]*DW**2)//den
            return y if x>=0 else -y
        w=np.vectorize(scaled,otypes=[object])(num)
        assert max(abs(x) for x in w.flat)<2*DW
        W[t]=w
        # Rational legs Wround/DY approximate W/(DW sqrt(c)).
        def round_to_rational(x):
            y=isqrt((x*x*(DY//DW)**2)//c[t])
            assert c[t]*y*y<=x*x*(DY//DW)**2<c[t]*(y+1)**2
            return y if x>=0 else -y
        Wround[t]=np.vectorize(round_to_rational,otypes=[object])(w)
    body={str(t):a.tolist() for t,a in W.items()}
    digest=sha256(json.dumps(body,sort_keys=True,separators=(",",":")).encode("ascii")).hexdigest()
    assert digest==LEGS
    log("reconstructed W",digest)
    # Each physical angular entry before normalization is <= sqrt(c)<2^15.
    # |A_m|_entry<2 in both W and Wround.  Telescoping 2n factors gives
    # an induced HS insertion error strictly below 10^-22 for n=1,2.
    for n in (1,2):
        e=5**(2*n)*81*(2*n)*3146**(2*n-1)*F(1573*2**15,DY)
        assert e<F("1e-22")
        log("W physical insertion error < 1e-22, sites",n)
    return g,inv,Wround

def combine(raw,c,gram,m):
    terms=[]
    if not m:
        return [(j,l,A,A*c[j,l]) for (j,l),A in raw.items()],1
    den=lcm(*(x.denominator for _,y in gram[m].values() for x in y.flat))
    for (j,l),(ks,y) in gram[m].items():
        seq=[raw[j,k]@raw[k,l] for k in ks]
        for a,row in zip(seq,y):
            assert all((x*den).denominator==1 for x in row)
            right=sum(int(x*den)*r for x,r in zip(row,seq))
            terms.append((j,l,a,right))
    return terms,den

def propose(d,terms,goal):
    # The proposal uses a finite geometric series on positive matrices.
    eye={j:np.eye(d[j]) for j in J}
    ans=eye
    for _ in range(220):
        dst={j:np.zeros_like(e) for j,e in eye.items()}
        for j,k,a,b in terms:
            dst[j]+=a@ans[k]@b.T
        out={j:e.copy() for j,e in eye.items()}
        for j,k,a,b in terms:
            out[k]+=((2*j+1)/((2*k+1)*float(goal)**2))*((a.T@dst[j])@b)
        ans={j:(z+z.T)/2 for j,z in out.items()}
    return ans

def quantize(a):
    return np.vectorize(lambda x:int(round(float(x)*(1<<72))),otypes=[object])(a)

def definite(a):
    # A rounded approximate inverse Cholesky is just a proposed integer
    # congruence. Strict diagonal dominance of the transformed matrix
    # proves both the nonsingularity of that congruence and positivity.
    assert np.array_equal(a,a.T)
    scale=max(abs(x) for x in a.flat)
    assert scale>0
    normalized=np.vectorize(lambda x:float(F(x,scale)),otypes=[float])(a)
    tr=quantize(np.linalg.inv(np.linalg.cholesky(normalized)))
    v=tr@a@tr.T
    margin=min(2*row[t]-sum(map(abs,row)) for t,row in enumerate(v))
    assert margin>0
    return F(margin,max(v.diagonal()))

def check(d,raw,scale,c,gram,m,g=None,inv=None):
    goal=(F("1.01"),F("1.04"),F("4.2"))[m]
    label=("T","abs(Y)","Y^2")[m]
    n=1 if not m else 2
    terms,den=combine(raw,c,gram,m)
    norm=den*scale**(2*n)
    def approx(j,l,a,div):
        x=np.vectorize(lambda z:float(F(z,div)),otypes=[float])(a)
        if g is not None:
            x=(g[j].astype(float)/float(DG))@x@(inv[l].astype(float)/float(DG))
        return x
    proposal=[(j,l,approx(j,l,a,scale**n),approx(j,l,b,den*scale**n)) for j,l,a,b in terms]
    state=propose(d,proposal,goal)
    if g is None:
        metric={j:np.eye(d[j],dtype=object) for j in J}
    else:
        metric={j:g[j].T@g[j] for j in J}
        it={j:inv[j].astype(float)/float(DG) for j in J}
        state={j:it[j]@state[j]@it[j].T for j in J}
    x={j:quantize((v+v.T)/2) for j,v in state.items()}
    xmargin=min(definite(t) for t in x.values())
    y={j:np.zeros_like(v) for j,v in x.items()}
    z={j:np.zeros_like(v) for j,v in x.items()}
    for j,l,a,b in terms:
        y[j]+=(a@x[l])@b.T
    for j in J:
        y[j]=metric[j]@y[j]@metric[j]
    for j,l,a,b in terms:
        z[l]+=(2*j+1)*((a.T@y[j])@b)
    gaps=[]
    for l in J:
        h=metric[l]@x[l]@metric[l]
        residual=(2*l+1)*goal.numerator**2*norm**2*h-goal.denominator**2*z[l]
        gaps.append(definite(residual))
    # These are diagnostic dimensionless dominance ratios in the chosen
    # congruence basis, never spectral error estimates.
    log("PASS",("exact G" if g is not None else "W rounded"),label,"<=",goal,
        "22 positive-definiteness tests, scaled relative dominance lower /1e6",
        xmargin*10**6//1,min(gaps)*10**6//1)

if __name__=="__main__":
    d,M=raw_legs(sys.argv[1])
    z,c={},{}
    for t in M: z[t],c[t]=virtual(*t)
    g,inv,Wround=certified_legs(sys.argv[2],d,M,c)
    gram=build_angular(z,c)
    for m in (0,1,2):
        check(d,Wround,DY,c,gram,m)
    log("PASS W/DW unrounded local bounds 1.011, 1.041, 4.201")
    for m in (0,1,2):
        check(d,M,D0,c,gram,m,g,inv)
    log("PASS exact G local bounds 1.01, 1.04, 4.2, max KiB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
