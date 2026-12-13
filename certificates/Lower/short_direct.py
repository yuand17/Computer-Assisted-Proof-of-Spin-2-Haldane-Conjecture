"""Fresh D=111 proof from physical words and the neutral magnetic slice.

Uses p111_36.json only.  Run python -B short_direct.py p111_36.json short.json
beside the shared library products.so.  No spin model code imported.
"""
import sys, ctypes, json, time, hashlib
from pathlib import Path
from itertools import product
from functools import lru_cache
from math import comb, isqrt
from fractions import Fraction as F
import numpy as np

if not __debug__:
    raise RuntimeError("Python assertions required")
START = time.monotonic()
def log(*msg):
    print(f"[{time.monotonic()-START:8.2f}s]", *msg, flush=True)

K = F("4.76124821542906")
G = 1 << 180              # initial assembly
R = 1 << 24
S = R**4                  # matrix centers
F_BASIS = 48
LENGTHS = (12,14,16,18,20,24,28,32,36,38)
TARGETS = (277800,233200,200100,174200,153900,125900,106700,91000,81500,83400)
P111 = "b3f692ac5acf3d5f166ab1f944e1dd66daff2c23f84f9aa4c46ae0ce1014dbc1"
HERE = Path(__file__).resolve().parent
SO = ctypes.CDLL(str(HERE / "products.so"))
for fn in (SO.multiply, SO.pairing):
    fn.argtypes = [ctypes.c_int, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p]
    fn.restype = None

def floor_sqrt(x):
    assert x >= 0
    return isqrt(x.numerator // x.denominator)

def ceil_sqrt(x):
    n = floor_sqrt(x)
    return n + (n*n<x)

@lru_cache(None)
def components(i,j,s,p):
    # Coupled matrix basis in the unnormalised binomial gauge g_i X / g_j.
    # Highest component commutes with J_+. Lower using J_- X - X J_-.
    assert abs(i-j) <= s <= i+j and -s <= p <= s
    b = {a-j:F(comb(i+j-s,a),comb(2*j,a)) for a in range(i+j-s+1)}
    for m in range(s,p,-1):
        b = {q:(i+q+m)*b.get(q,0)-(j+q)*b.get(q-1,0)
             for q in range(-j,j+1) if abs(q+m-1)<=i}
    squares = {q:t**2*F(comb(2*j,j+q),comb(2*i,i+q+p)) for q,t in b.items()}
    norm = sum(squares.values())
    assert norm>0
    return {q:z/norm if b[q]>=0 else -z/norm for q,z in squares.items()}

def coefficient(i,j,s,p,q,num=1,densq=1):
    signed = components(i,j,s,p).get(q,0)
    x = floor_sqrt(F(abs(signed)*num**2*G**2,densq))
    return -x if signed*num<0 else x

def load_basis(path):
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == P111
    trial = json.loads(raw)
    d = {int(i):a for i,a in trial["d"].items()}
    assert list(d.values()) == [3,7,6,4,2,1] and list(d) == list(range(6))
    labels = [(i,a) for i in d for a in range(d[i])]
    groups = {m:[x for x in labels if x[0]>=abs(m)] for m in range(-5,6)}
    assert max(map(len,groups.values()))<=23 and sum(map(len,groups.values()))==111
    slots = {(m,i,a):j for m,block in groups.items() for j,(i,a) in enumerate(block)}
    # One entry of the virtual spin-two matrices, inverse-binomial gauge undone.
    def b(i,a,j,c):
        if abs(i-j)>2 or i+j<2:
            return 0
        if i>j:
            return (-1)**(i+j)*b(j,c,i,a)
        mat=trial["b"][f"{i}.{j}"]
        val=mat[a][c]
        assert i!=j or val==mat[c][a]
        assert type(val)==int and abs(val)<2**49
        return val
    def letter(p,m):
        return np.array([[coefficient(i,j,2,p,m,z,5*2**(2*F_BASIS)) if
                          (z:=b(i,a,j,c)) else 0 for j,c in groups[m]]
                          for i,a in groups[m+p]],dtype=object)
    letters={(p,m):letter(p,m) for p in range(-2,3) for m in groups if m+p in groups}
    for (p,m),x in letters.items():
        assert np.array_equal(x,(-1)**abs(p)*letters[-p,m+p].T)
        assert np.max(abs(x))<=G
    # Neutral magnetic slice. P_s contains all ordered multiplicity pairs,
    # with no use of exchange parity or assumptions about equal eigenvalues.
    offsets, dim = {}, 0
    for m,block in groups.items():
        offsets[m] = slice(dim,dim+len(block)**2)
        dim += len(block)**2
    assert dim==1785
    proj={}
    for s in range(11):
        pairs=[(i,a,j,c) for i,a in labels for j,c in labels if abs(i-j)<=s<=i+j]
        cols=[]
        for q in groups:
            run=[]
            for col,(i,a,j,c) in enumerate(pairs):
                if abs(q)>min(i,j): continue
                y=coefficient(i,j,s,0,q)
                if not y: continue
                slot=offsets[q].start+slots[q,i,a]*len(groups[q])+slots[q,j,c]
                run.append((col,slot,y))
            if run:
                c,r,w=zip(*run)
                assert len(set(c))==len(c)==len(set(r))
                cols.append((list(c),list(r),np.array(w,dtype=object)))
        proj[s]=(len(pairs),cols)
    assert sum(n*(2*s+1) for s,(n,_) in proj.items()) == 111**2
    assert sum(n for n,_ in proj.values()) == dim
    return letters,groups,offsets,proj

@lru_cache(None)
def row_of_Y(word,pos):
    # S_z S_z + (S_+ S_- + S_- S_+)/2 + K I in an orthonormal basis.
    a,b = word[pos:pos+2]
    row=[(word,int(G*(a*b+K)))]
    for p in (-1,1):
        if abs(a+p)>2 or abs(b-p)>2: continue
        coeff2=(6-a*(a+p))*(6-b*(b-p))
        value=isqrt(G**2*coeff2//4)
        row.append((word[:pos]+(a+p,b-p)+word[pos+2:],value))
    assert len(row)<=3 and all(abs(c)<=9*G for _,c in row)
    return row

def act(t,pos):
    return {w:sum(x*t[v] for v,x in row_of_Y(w,pos))//G for w in t}

def build_maps(letters,groups,offsets):
    result=[np.zeros((1785,1785),dtype=object) for _ in range(4)]
    @lru_cache(None)
    def word(w,m):
        if len(w)==1:
            return letters[w[0],m]
        if m+sum(w[1:]) not in groups:
            return np.zeros((len(groups[m+sum(w)]),len(groups[m])),dtype=object)
        return (letters[w[0],m+sum(w[1:])] @ word(w[1:],m))//G

    def put(blocks,bra,ket,o,h,t):
        # Reshape ket_{ik} times bra_{jl} to (ij,kl) for the real MPS.
        n,m=len(groups[t]),len(groups[h])
        raw=np.zeros((n,m,n,m),dtype=object)
        for w in ket:
            raw += ket[w][:,:,None,None]*bra[w][None,None,:,:]
        blocks[o][offsets[t],offsets[h]]=raw.transpose(0,2,1,3).reshape(n*n,m*m)//G
    for length in (1,2,3):
        words=list(product(range(-2,3),repeat=length))
        for h,t in product(groups,repeat=2):
            src={w:word(w,h) for w in words if sum(w)==t-h}
            if not src: continue
            if length==1:
                put(result,src,src,0,h,t)
            if length==2:
                y=act(src,0)
                put(result,src,y,1,h,t)
                put(result,src,act(y,0),2,h,t)
            if length==3:
                ab=act(act(src,1),0)
                ba=act(act(src,0),1)
                put(result,src,{w:ab[w]+ba[w] for w in src},3,h,t)
        log("physical insertion width",length)
    return result

def project(A,proj):
    # Integer projection of the rounded full M=0 transfer to irreducible spin s.
    n,coeffs=proj
    x=np.zeros((n,A.shape[1]),dtype=object)
    for c,r,w in coeffs:
        x[c,:] += w[:,None]*A[r,:]
    z=np.zeros((n,n),dtype=object)
    for c,r,w in coeffs:
        z[:,c] += x[:,r]*w[None,:]
    rounded=z >> (3*180-96)
    # Each pre-rounding error is < 2^-130, hence < 2/S including rounding.
    assert np.max(abs(rounded-rounded.T))<=4
    return Matrix.from_grid(rounded,2*n)

def exact_dot(a,b):
    assert a.shape==b.shape and a.flags.c_contiguous and b.flags.c_contiguous
    digits=np.empty(12,dtype=np.int64)
    SO.pairing(a.shape[1],a.ctypes.data,b.ctypes.data,digits.ctypes.data)
    return sum(int(x)*R**k for k,x in enumerate(digits))

class Matrix:
    """Euclidean Frobenius radius e at scale 1/S."""
    def __init__(self,t,e):
        n=t.shape[1]
        assert t.shape==(5,n,(n+7)//8*8) and t.dtype==np.int64 and t.flags.c_contiguous
        assert 0<n<=400 and np.max(t)<R and np.min(t)>-R and not t[:,:,n:].any()
        assert np.min(t[:4])>=0
        self.t,self.e=t,e
        self.fn=ceil_sqrt(exact_dot(t,t))
    @staticmethod
    def from_grid(y,e):
        n=len(y)
        t=np.zeros((5,n,(n+7)//8*8),dtype=np.int64)
        for j in range(4):
            t[j,:,:n]=y % R
            y=y//R
        assert np.max(abs(y))<R
        t[4,:,:n]=y
        return Matrix(t,e)
    def back(self):
        n=self.t.shape[1]
        return sum(z[:,:n].astype(object)*R**k for k,z in enumerate(self.t))
    def cost(self,other):
        return self.fn*other.e + other.fn*self.e + self.e*other.e
    def __matmul__(self,other):
        a,b=self.t,other.t
        assert a.shape==b.shape
        n=a.shape[1]
        packed=np.ascontiguousarray(b.reshape(5,n,-1,8).transpose(2,1,0,3))
        result=np.empty_like(a)
        SO.multiply(n,a.ctypes.data,packed.ctypes.data,result.ctypes.data)
        e=(self.cost(other)+S-1)//S+n
        return Matrix(result,e)
    def transposed(self):
        n=self.t.shape[1]
        y=np.zeros_like(self.t)
        y[:,:,:n]=self.t[:,:,:n].transpose(0,2,1)
        return y
    def product_trace(self,other):
        a=exact_dot(self.transposed(),other.t)
        e=self.cost(other)
        return a-e,a+e

def integer_tests():
    from random import Random
    rng=Random(6200)
    for n in [1,6,9,13,32,51,71,382,400]:
        v=[-(R-1)*S,-S-1,-S,-S+1,0,1,-1,S,R*S-1]
        if n<=71:
            # Arbitrary signed centers in a range where product entries fit.
            a,b=[np.array([[rng.randrange(-S,S) for _ in range(n)]
                            for _ in range(n)],dtype=object) for _ in range(2)]
        else:
            # Near-worst carries, including extreme signed digits in the input.
            a,b=[np.array([[rng.choice(v) for _ in range(n)] for _ in range(n)],dtype=object),
                 np.eye(n,dtype=object)*S]
        A,B=Matrix.from_grid(a,0),Matrix.from_grid(b,0)
        assert np.array_equal(A.back(),a) and np.array_equal(B.back(),b)
        c=(a@b)//S if n<=71 else a
        assert np.array_equal((A@B).back(),c)
        assert exact_dot(A.t,B.t)==sum((a*b).flat)
        assert exact_dot(A.t,A.t)==sum((a*a).flat)
        assert exact_dot(A.transposed(),B.t)==sum((a.T*b).flat)
    log("signed integer test vs Python integers, sizes through 400 PASS")

def sector(t,b,v,w):
    @lru_cache(None)
    def power(k):
        if k==1: return t
        return power(k//2)@power((k+1)//2)
    @lru_cache(None)
    def first(k):
        return b if k==0 else b@power(k)
    out={}
    for n in LENGTHS:
        z=power(n//2).product_trace(power(n//2))
        m=b.product_trace(power(n-2))
        r=[v.product_trace(power(n-2)),w.product_trace(power(n-3))]
        r.extend(first(k).product_trace(first(n-4-k)) for k in range(n-3))
        assert len(r)==n-1
        out[n]=[z,[n*x for x in m],[n*sum(x) for x in zip(*r)]]
    power.cache_clear()
    first.cache_clear()
    return out

def run(path,dest):
    integer_tests()
    letters,groups,offsets,proj=load_basis(path)
    log("basis verified, dimensions",[n for n,_ in proj.values()])
    arrays=build_maps(letters,groups,offsets)
    sums={n:[[0,0] for _ in range(3)] for n in LENGTHS}
    for s,basis in proj.items():
        vals=sector(*(project(a,basis) for a in arrays))
        for n in sums:
            for j,h in product(range(3),range(2)):
                sums[n][j][h]+=(2*s+1)*vals[n][j][h]
        log("spin",s,"dimension",basis[0],"complete")
    density=K-F("4.795")
    for n,h in zip(LENGTHS,TARGETS):
        margin=[]
        for x in [n*density,F(-h,10**6)]:
            g=F(2,n)
            coeff=[x*(x+g),-2*x-g,1]
            up=sum(q*r[q>0] for q,r in zip(coeff,sums[n]))/S**2
            margin.append((-10**12*up)//1)
        log("n",n,"endpoint floors",margin)
        assert n*density<F(-h,10**6) and min(margin)>0 and sums[n][0][0]>0
        density=F(-h,n*10**6)
    obj={"sha":P111, "moment_denominator":S**2, "dimensions":[a[0] for a in proj.values()],
          "results":{n:{"outer_numerators":sums[n]} for n in LENGTHS}}
    dest.write_text(json.dumps(obj,indent=2)+"\n",encoding="utf-8")
    log("PASS full physical-word short contractions",hashlib.sha256(dest.read_bytes()).hexdigest())

if __name__=="__main__":
    run(Path(sys.argv[1]),Path(sys.argv[2]))
