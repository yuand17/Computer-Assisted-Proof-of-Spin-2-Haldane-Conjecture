"""Tighter CP majorant by exact spin projection of the absolute insertion.

Run in the review directory with python -B positive_abs.py, one CPU.
All accepted inequalities use exact integer arithmetic.
"""
from positive_cone import *
from math import lcm,prod
if not __debug__:raise RuntimeError("Enable assertions")

def projector():
    eye=np.eye(25,dtype=object)
    a=action(2,0)-K*eye
    assert not any((2*a%DEN).flat)
    h=2*a//DEN
    levels=[j*(j+1)-12 for j in range(5)]
    den=[prod(e-f for f in levels if f!=e) for e in levels]
    s=lcm(*den)
    ps=[]
    for j,(e,t) in enumerate(zip(levels,den)):
        p=eye*(s//t)
        for f in levels:
            if f!=e:p=p@(h-f*eye)
        assert np.array_equal(p@p,s*p) and np.array_equal(h@p,e*p)
        assert np.trace(p)==s*(2*j+1)
        ps.append(p)
    assert np.array_equal(sum(ps),s*eye)
    return s,ps,levels

def gram(paths,measure):
    j,l=paths[0][0],paths[0][-1]
    vec=np.zeros((len(paths),25),dtype=object)
    wt=np.zeros(25,dtype=object)
    for i,(a,b) in enumerate(words(2)):
        m0=4-a-b-j
        if abs(m0)>l:continue
        wt[i]=comb(2*l,l+m0)*comb(4,a)*comb(4,b)
        for r,(_,k,_) in enumerate(paths):
            vec[r,i]=form(k,l).get((b,m0+l),0)*form(j,k).get((a,m0+b-2+k),0)
    z=(vec*wt)@measure@vec.T
    assert np.array_equal(z,z.T)
    return z

def abs_terms(b,m=1):
    s,ps,es=projector()
    measure=sum(abs(K+(DEN//2)*e)**m*p for e,p in zip(es,ps))
    den=D**4*s*DEN**m
    terms=[];flt=[]
    for j,l in product(d,repeat=2):
        paths=[(j,k,l) for k in d if (j,k) in b and (k,l) in b]
        if not paths:continue
        seq=[b[j,k]@b[k,l] for _,k,_ in paths]
        g=gram(paths,measure)
        if m==2:assert np.array_equal(g,s*table(paths)[1])
        for i,a in enumerate(seq):
            z=sum((c*r for c,r in zip(g[i],seq)),np.zeros_like(a))
            terms.append((j,l,a,z))
            flt.append((j,l,a.astype(float)/float(D**2),z.astype(float)/float(den//D**2)))
    return den,terms,flt

def verify(b,m,goal):
    den,terms,flt=abs_terms(b,m)
    x=proposal(flt,goal)
    if goal is None:return
    assert all(strict(v) for v in x.values())
    z=project(terms,x,True)
    p,q=goal.numerator,goal.denominator
    for j,v in x.items():
        assert strict((2*j+1)*p*p*den*den*v-q*q*z[j]),(m,j)
    progress("strict cone witness",m,str(goal))

def main():
    assert all(os.getenv(k)=="1" for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"))
    b=legs(core.Tensor())
    verify(b,1,F('1.04'))
    verify(b,2,F('4.2'))
    progress("peak",getattr(psutil.Process().memory_info(),"peak_wset",None))
if __name__=="__main__":main()
