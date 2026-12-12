"""Operator norm bounds on the ordinary channel and the squared insertion.

Use positive scalar witnesses for Phi^* Phi. The proposal is binary64.
The acceptance matrix computations and strict inequalities are integers.
"""
from scalar_transfer import *
if not __debug__:raise RuntimeError("Enable assertions")

def maps(b,n):
    den=D**(2*n)*DEN**(2*(n-1))
    terms=[];flt=[]
    for j,l,seq,fields in tiles(b,n):
        for i,a in enumerate(seq):
            z=sum((c*r for c,r in zip(fields[-1][i],seq)),np.zeros_like(a))
            terms.append((j,l,a,z))
            flt.append((j,l,a.astype(float)/float(D**n),z.astype(float)/float(den//D**n)))
    return den,terms,flt

def project(terms,x,exact=False):
    y={j:np.zeros_like(r) for j,r in x.items()}
    z={j:np.zeros_like(r) for j,r in x.items()}
    for j,l,a,b in terms:y[j]+=(a@x[l])@b.T
    for j,l,a,b in terms:z[l]+=(2*j+1)*((a.T@y[j])@b)
    if exact:return z
    return {j:(v+v.T)/(2*(2*j+1)) for j,v in z.items()}

def proposal(flt,goal):
    I={j:np.eye(n) for j,n in d.items()}
    x=I
    for k in range(60):
        y=project(flt,x)
        h=max(np.max(np.abs(v)) for v in y.values())
        x={j:v/h for j,v in y.items()}
    progress("estimated Hilbert-Schmidt norm",h**.5)
    if goal is None:return
    y=I
    for k in range(160):
        z=project(flt,y)
        y={j:I[j]+v/float(goal**2) for j,v in z.items()}
    def q(x):return int(round(float(x)*2**64))
    return {j:np.vectorize(q,otypes=[object])(v) for j,v in y.items()}

def strict(X):
    # Borrow only a change of basis from numerical linear algebra.
    assert np.array_equal(X,X.T)
    scale=max(abs(v) for v in X.flat)
    assert scale>0
    Q=np.linalg.eigh(np.array(X/scale,dtype=float))[1]
    A=np.vectorize(lambda v:round(float(v)*2**64),otypes=[object])(Q)
    B=(A.T@X)@A
    return all(2*B[i,i]>sum(abs(v) for v in row) for i,row in enumerate(B))

def test(b,n,goal):
    den,terms,flt=maps(b,n)
    x=proposal(flt,goal)
    if goal is None:return
    assert all(strict(v) for v in x.values())
    z=project(terms,x,True)
    p,q=goal.numerator,goal.denominator
    for j,v in x.items():
        R=(2*j+1)*p*p*den*den*v-q*q*z[j]
        assert strict(R),(n,j)
    progress("strict cone witness",n,str(goal))

def main():
    assert all(os.getenv(k)=="1" for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"))
    b=legs(core.Tensor())
    for n,target in enumerate((F("1.01"),F("4.2")),1):
        test(b,n,target)
    progress("peak",getattr(psutil.Process().memory_info(),"peak_wset",None))
if __name__=="__main__":main()
