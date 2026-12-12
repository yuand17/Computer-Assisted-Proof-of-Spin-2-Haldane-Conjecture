"""Verify the short twisted spectra as independent signed integer enclosures.

Use workers/local/audit_eight.py for its alternate matrix construction and
positive-subspace test.  The odd charges require separate guards and an extra
half-turn.  Run with --odd for only the additional two small widths.
"""
import argparse
import inspect
import os
from pathlib import Path
from fractions import Fraction as F
import resource
import sys
from time import perf_counter

if not __debug__:
    raise RuntimeError("Enable assertions")
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
             "NUMEXPR_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[name] = "1"

from pressure_signs import ROOT, ROWS, CUTS, levels, moments, down, up
sys.path.insert(0,str(ROOT/"workers"/"local"))
import audit_eight as a

# The trigonometric routine accepts even denominators. Double both labels.
old_phase=a.phase
def phase(k,n):
    return old_phase(2*k,2*n)
a.phase=phase
a.CUTS.update(CUTS)
assert a.E==F(1,2**22) and a.OUTER==F(1,2**20)
old_cg=a.la.cg
cg_name="rtol" if "rtol" in inspect.signature(old_cg).parameters else "tol"
def cg(*args,**kwargs):
    for key in ("tol","rtol"):
        if key!=cg_name and key in kwargs:
            assert cg_name not in kwargs
            kwargs[cg_name]=kwargs.pop(key)
    return old_cg(*args,**kwargs)
a.la.cg=cg

# Guard dimensions even when the sparse solver is used only for proposals.
old_eigsh=a.la.eigsh
def eigsh(mat,*args,k,**kwargs):
    val,vec=old_eigsh(mat,*args,k=k,**kwargs)
    assert val.shape==(k,) and vec.shape==(mat.shape[0],k)
    return val,vec
a.la.eigsh=eigsh

def odd(n):
    assert n in (5,7)
    allrows=a.read(f"short{n}.txt")
    rows={(r["mag"],r["k"],r["angle"]):r for r in allrows if "k" in r}
    guard={r["mag"]:r for r in allrows if "k" not in r}
    assert len(rows)+len(guard)==len(allrows)
    assert set(guard)==set(range(3,2*n+1))
    low={i:[] for i in a.ANGLES}
    worst=F(1000)
    count=0
    for m in range(2*n+1):
        data=a.words(n,m)
        piv,slack=a.choose(n,m,data,CUTS[n])
        assert slack>0
        if m>=3:
            assert not len(piv) and F(guard[m]["lower"])==CUTS[n]+F(1,4)-a.OUTER
            continue
        for h in a.ANGLES:
            dim=0
            for k in range(n if m else n//2+1):
                ids,x,y=a.matrix(n,data,k,h+15)
                r=rows.pop((m,k,h+15))
                assert len(ids)==r["dim"] and n==r["n"]
                z=r["low"]
                assert len(z)<len(ids)-1
                p=a.np.isin(ids,piv)
                worst=min(worst,a.rank_bound(x,y,p,n,len(z)))
                a.check_low(x,y,z,n)
                j=1 if m or k==0 else 2
                dim+=j*len(ids)
                low[h].extend(z*(2 if m else j))
                count+=1
            assert dim==sum(map(int,data[0]))
    assert not rows and worst>0 and count==5*(2*n+n//2+1)
    print("odd",n,"blocks",count,"high charges",len(guard),"margin lower",down(worst),flush=True)
    return low,[]

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--odd",action="store_true")
    parser.add_argument("--even",action="store_true")
    args=parser.parse_args()
    assert not (args.odd and args.even)
    a.START=perf_counter()
    print("pid",os.getpid(),flush=True)
    for n in range(4,9):
        if (args.odd and not n%2) or (args.even and n%2):
            continue
        spec=levels(n)
        low,extra=odd(n) if n%2 else a.spectrum(n)[:2]
        def norm(ls):
            return sorted((F(l,10**9),F(h,10**9)) for l,h in ls)
        assert norm(extra)==sorted(spec[1])
        assert all(norm(low[k])==sorted(spec[0][k]) for k in a.ANGLES)
        for b,_,boxes,_ in ROWS:
            if n not in boxes:
                continue
            l,h=moments(n,b,spec)
            x,y=map(F,boxes[n])
            assert x<=l<=h<=y
            print("checked",n,b,"A",down(l),up(h),flush=True)
    print("PASS, seconds",round(perf_counter()-a.START,3),
          "peak KiB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)

if __name__=="__main__":
    main()
