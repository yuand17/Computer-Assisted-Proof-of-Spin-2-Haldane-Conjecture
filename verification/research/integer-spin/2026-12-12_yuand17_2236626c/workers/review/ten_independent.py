"""Independent ten-site ground lower bound, using rotation orbits only.

Every vector update and comparison uses integers. There is no EVD, reflection,
spin-flip quotient or rounding of guessed amplitudes from another proof.
"""
import numpy as np
from scipy.sparse import csr_matrix
from time import perf_counter
import psutil,os
if not __debug__:raise RuntimeError("Enable assertions")
S=5**9
def minimum(v):
    y=v.copy();m=v.copy()
    for _ in range(9):
        y=(y%S)*5+y//S
        m=np.minimum(y,m)
    return m

def matrix():
    x=np.arange(5**5,dtype=np.int64)
    total=sum(x//(5**i)%5 for i in range(5))
    full=np.concatenate([(x[total==a,None]*3125+x[total==20-a]).ravel() for a in range(21)])
    assert len(full)==856945
    reps=np.sort(full[full==minimum(full)])
    del full
    n=len(reps)
    c=np.empty((n,21),dtype=np.int32)
    w=np.empty((n,21),dtype=np.int64)
    c[:,0]=np.arange(n);w[:,0]=80
    for i in range(10):
        h=5**i;k=5**((i+1)%10)
        a=reps//h%5;b=reps//k%5
        w[:,0]-=2*(a-2)*(b-2)
        for t in (1,-1):
            j=2*i+(1 if t==1 else 2)
            if t==1:w[:,j]=(a+1)*(5-b)*((a<4)&(b>0))
            else:w[:,j]=(5-a)*(b+1)*((a>0)&(b<4))
            y=minimum(reps+t*(h-k)*(w[:,j]!=0))
            c[:,j]=np.searchsorted(reps,y)
            assert np.array_equal(reps[c[:,j]],y)
    assert w.min()>=0 and w.sum(axis=1).max()<=480
    print("rotation orbits",n,"largest row",w.sum(axis=1).max(),flush=True)
    return csr_matrix((w.ravel(),c.ravel(),21*np.arange(n+1,dtype=np.int32)),shape=(n,n))

def main():
    s=perf_counter()
    assert all(os.getenv(k)=="1" for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"))
    print("pid",os.getpid(),"available",psutil.virtual_memory().available,flush=True)
    M=matrix()
    B=2**46
    h=np.full(M.shape[0],2**22,dtype=np.int64)
    l=np.zeros_like(h)
    for step in range(1,601):
        assert 0<=h.min() and h.max()<B and 0<=l.min() and l.max()<B
        H=M@h;L=M@l
        if step%25==0:
            d=1759*h-10*H+(1759*l-10*L)//B
            if d.min()>=0 and np.all((h>0)|(l>0)):
                # A strict comparison can be checked on the remaining digits.
                assert np.all((d>0)|((1759*l-10*L)%B>0))
                upper=max((10**8*(int(y)*B+int(z))+int(u)*B+int(v)-1)//(int(u)*B+int(v))
                          for y,z,u,v in zip(H,L,h,l))
                print("step, maximum ratio in 1e-8 units",step,upper,flush=True)
                assert upper<17590000000
                if upper<17589689200:
                    print("E10 > -47.948446. seconds,peak",perf_counter()-s,getattr(psutil.Process().memory_info(),"peak_wset",None))
                    return
        z=((H%176)*B+L)//176
        h=H//176+z//B;l=z%B
    raise AssertionError("did not reach target within 600 steps")
if __name__=="__main__":main()
