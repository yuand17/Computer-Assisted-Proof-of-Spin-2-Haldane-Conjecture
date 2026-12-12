"""Apply exact interpolation tiles to represented magnetic states.

Only two adjacent layers are kept. The lifted map for a physical letter
5*a+b is X -> A_a X A_b^T. Its adjoint reverses input/output charges.
"""
from collections import defaultdict
from fractions import Fraction as F
import numpy as np
from magnetic import digits,mm,carry,times,qscale,combine,scale,dot,norm,BASE,GRID
from core import up
from skeleton import skeleton,bond_entries

class MPO:
    def __init__(self,mag,max_order=4):
        self.mag=mag
        self.tiles={};self.actions={}
        for ell in range(1,max_order+1):
            for k,(entries,den) in bond_entries(ell,max_order).items():
                n=ell+1
                self.tiles[ell,k]=skeleton(entries,den,n//2)
                if k<=2:
                    for adj in (True,False):
                        a,b,c=skeleton(entries,den,n if adj else 0)
                        assert set(c)=={(0,0)}
                        self.actions[ell,k,adj]=(a if adj else b,c[0,0])

    def layer(self,atoms,layer,adj=False):
        n,m,edges=layer
        assert len(atoms)==n and n<=33 and m<=33
        groups=defaultdict(lambda:defaultdict(list))
        costs=np.zeros((m,n),dtype=object)
        labels=defaultdict(list)
        for i,sym,j,c in edges:
            a,b=divmod(sym,5)
            assert abs(c)<=F(11,10)
            groups[i][a-2].append((b-2,j,qscale(c)))
            costs[j,i]+=1
            labels[i,j].append((a,b))
        assert max(costs.flat)<=5
        assert all(len({a-b for a,b in e})==1 and len(e)==len(set(e)) for e in labels.values())
        y=[{} for _ in range(m)]
        errors=[F(0)]*m
        for i,(x,ex,nx) in enumerate(atoms):
            for j in range(m):
                # One real shift per MPO edge, at most five terms of weight 1.1.
                if costs[j,i]:
                    errors[j]+=F(17,10)*ex+F("1e-18")*(1+nx)
            for (r,q),z in x.items():
                for a,terms in groups[i].items():
                    rp=r-a if adj else r+a
                    if rp not in self.mag.n:continue
                    left=self.mag.A[a,rp].transpose(0,2,1) if adj else self.mag.A[a,r]
                    temp=mm(left,z)
                    cache={}
                    for b,j,c in terms:
                        qp=q-b if adj else q+b
                        if qp not in self.mag.n:continue
                        if b not in cache:
                            right=self.mag.A[b,qp] if adj else self.mag.A[b,q].transpose(0,2,1)
                            cache[b]=mm(temp,right)
                        val=times(c,cache[b])
                        if (rp,qp) in y[j]:y[j][rp,qp]+=val
                        else:y[j][rp,qp]=val.copy()
        out=[]
        for i,u in enumerate(y):
            x={key:carry(v) for key,v in u.items()}
            assert len({r-q for r,q in x})<=1
            out.append((x,up(errors[i]),norm(x)))
        return out

    def pass_side(self,levels,state,adj):
        atoms=[state]
        for t in levels:atoms=self.layer(atoms,t,adj)
        return atoms

    def pair(self,ell,k,left,right):
        la,ra,coupling=self.tiles[ell,k]
        y=self.pass_side(la,left,True)
        x=self.pass_side(ra,right,False)
        value=F(0);err=F(0)
        for (i,j),c in coupling.items():
            yi,ey,ny=y[i]
            xj,ex,nx=x[j]
            value+=c*dot(yi,xj)
            err+=abs(c)*(ey*nx+ex*ny+ex*ey)+F(1,2**110)*(nx+ex)*(ny+ey)
        return value,up(err)

    def action(self,ell,k,source,adj=False):
        layers,c=self.actions[ell,k,adj]
        z=self.pass_side(layers,source,adj)
        assert len(z)==1
        x,e,n=z[0]
        y=scale(c,x)
        err=abs(c)*e+F("3e-21")+F(2,GRID)*(n+e)
        return y,up(err),norm(y)

def lifted(x,error=F("3e-21")):return x,error,norm(x)

def inspect():
    from control import Toy,dense_magnetic,exact_operators
    from core import Sector
    from magnetic import Magnetic,fl
    rng=np.random.default_rng(20261212)
    t=Toy({0:1,1:2,2:1},rng)
    mag=Magnetic(t)
    sec=Sector(t,1,-1)
    x=mag.embed(sec,rng.normal(size=sec.shape[0]))
    y=mag.embed(sec,rng.normal(size=sec.shape[0]))
    tx,ty,bx,by,v,w=mag.tiles(x,y)
    mpo=MPO(mag)
    for ell,k,target in [(1,1,dot(y,bx)),(1,2,v/2),(2,2,w/2)]:
        z,e=mpo.pair(ell,k,lifted(y),lifted(x))
        assert abs(z-target)<e+F("1e-12")
        for op,inp in [(False,x),(True,y)]:
            vtx,err,_=mpo.action(ell,k,lifted(inp),op)
            actual=dot(x if op else y,vtx)
            assert abs(actual-target)<err*4+F("1e-12")
    # Direct check via repeated physical actions on a 3-dimensional virtual
    # tensor, keeping a vector of length 5^(ell+1) for each virtual entry.
    t=Toy({1:1},rng);mag=Magnetic(t);sec=Sector(t,1,-1)
    x=mag.embed(sec,np.ones(1));y=x
    A,p=dense_magnetic(mag,x)
    b,_,_=exact_operators()
    mpo.mag=mag
    from math import factorial
    state=A.copy()
    for ell in range(1,5):
        state=(state[:,None]@A[None,:]).reshape(-1,3,3)
        reach={0:state.copy()}
        for k in range(1,5):
            updates={}
            for mask,h in reach.items():
                for i in range(ell):
                    v0=h.reshape(5**i,25,-1)
                    v1=(b@v0).reshape(-1,3,3)
                    k1=mask|(1<<i)
                    updates[k1]=updates.get(k1,0)+v1
            reach=updates
            if k<ell:continue
            a=reach[(1<<ell)-1]/factorial(k)
            expected=np.einsum("ab,mbc,cd,mad->",p.T,state,p,a)
            val,err=mpo.pair(ell,k,lifted(y),lifted(x))
            print((ell,k),float(val),float(err),abs(float(val)-expected))
            assert abs(float(val)-expected)<1.e-9
if __name__=="__main__":inspect()
