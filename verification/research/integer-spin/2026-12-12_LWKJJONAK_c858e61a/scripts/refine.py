"""Generate two optional D988 proposals with a single residual correction.
Use under the unmodified 12 December round root with intdot.so in TMPDIR.
This file supplies no accepted inequalities. Recheck every column from
scratch with the unchanged replay/intdot.py relay and endpoint.py.
"""
import sys
from pathlib import Path
import numpy as np
from scipy.linalg import eigh
sys.path[:0]=[str(Path("replay").resolve()),str(Path("workers/relay2").resolve())]
import intdot, balls, matrix, suggest
from balls import Ball,S
from angular import Geometry

def improve(g,v):
    t=g.T(v)
    def solve(a,**kwargs):
        # Eigensolver and first-order corrections are untrusted proposals.
        w,u=eigh(a,**kwargs)
        sel=np.flatnonzero(abs(w)>.36)
        x=u[:,sel].copy()
        y=Ball(np.rint(x*S).astype(np.int64))
        lam=np.rint(w[sel]*S).astype(np.int64)
        residual=t(y,matrix.ONE)-matrix.by_column(y,lam)
        gram=y.T.mul(y)-Ball(np.eye(len(sel),dtype=np.int64)*S)
        r=suggest.dense(residual)
        corr=u.T@r
        gap=w[sel][None,:]-w[:,None]
        gap[sel,np.arange(len(sel))]=1
        assert np.min(abs(gap))>1.e-10
        corr[sel,np.arange(len(sel))]=0
        dx=u@(corr/gap)-x*(0.5*np.diag(suggest.dense(gram)))
        u[:,sel]=x+dx
        w[sel]+=np.sum(x*r,axis=0)
        print('sector',v,'retained',len(sel),'proposal correction norm',np.linalg.norm(dx))
        return w,u
    suggest.eigh=solve
    res=suggest.propose(g,v)
    path=Path("scratch/relay")/f"s{v[0]}e{v[1]}.npz"
    with path.open("xb") as out:np.savez(out,**res)

if __name__=="__main__":
    v=tuple(map(int,sys.argv[1:]))
    assert v in [(0,1),(1,-1)]
    balls.exact_dot=intdot.exact_dot
    improve(Geometry(),v)
