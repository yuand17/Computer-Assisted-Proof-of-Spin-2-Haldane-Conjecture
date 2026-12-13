"""Matrix contractions on a 2^-110 grid, with Frobenius error radii."""
from reduced import *
import ctypes as ct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"Upper"))
lib = ct.CDLL(str(HERE/"libfixed.so"))
I = ct.c_int
ptr = ct.c_void_p
for name,sig in {
    'testprod':"ippp",'norm2':"ipp",'axpy':"ippp",'colscale':"iippp",
    'pairings':"iiipppi",'compact':"iippppppi",'mix':"iiippp",
    'new_tensor':"ippip",'drop_tensor':"p",'apply':"pippiipp",
    'dense':"pipipppp",
}.items():
    f = getattr(lib,name)
    f.argtypes = [I if c=="i" else ptr for c in sig]
    f.restype = ptr if name=="new_tensor" else None


def addr(a):
    assert a.flags.c_contiguous and a.flags.aligned and a.size
    return a.ctypes.data


def encode(n):
    return np.frombuffer(int(n).to_bytes(16,"little",signed=True),dtype="<i8")


def limbs(raw):
    x = np.array(raw,dtype=object)
    assert all(type(y) is int and -(1<<127)<=y<(1<<127) for y in x.flat)
    z = np.empty((*x.shape,2),np.int64)
    z[...,0].view(np.uint64)[...] = (x % (1<<64)).astype(np.uint64)
    z[...,1] = (x >> 64).astype(np.int64)
    return z


def unpack(a):
    return a[...,0].view(np.uint64).astype(object)+(a[...,1].astype(object)<<64)


def sqrtup(x):
    return Q(floor_root(x,F)+1,U) if x else Q(0)


def up(q):
    return Q(-((-q*U)//1),U)


def bound(n):
    return int(isqrt(n-1)+1) if n else 0


def raw_norm(a):
    out = np.zeros(6,np.uint64)
    lib.norm2(a.size//2,addr(a),addr(out))
    r,s,m = (int(x)+(int(y)<<64) for x,y in out.reshape(-1,2))
    return Q(bound(r)<<s,U),Q(m,U)


def linear(pairs):
    terms = [(Q(c),z) for c,z in pairs if c]
    assert terms
    data = np.zeros_like(terms[0][1].a)
    e = Q(0)
    for c,z in terms:
        assert z.a.shape == data.shape
        val = (c*U)//1
        key = encode(val)
        lib.axpy(z.size,addr(data),addr(z.a),addr(key))
        e += abs(c)*z.e + (z.norm+bound(z.size))/U
    return Mat(data,up(e))


def pick(x,column):
    return Mat(x.a[:,column:column+1].copy(),x.e)


class Mat:
    def __init__(self,a,e=0):
        assert a.dtype==np.int64 and a.ndim==3 and a.shape[2]==2 and a.size and a.flags.c_contiguous
        self.a=a
        self.size=a.size//2
        self.n,self.w=a.shape[:2]
        self.e=up(Q(e))
        self._norm=None
        assert 0<=self.e and self.size<1<<27

    @property
    def norm(self):
        if self._norm is None:
            self._norm=raw_norm(self.a)
        return self._norm[0]

    @property
    def max(self):
        _ = self.norm
        return self._norm[1]

    def scale_columns(self,values):
        v = list(map(Q,values))
        assert self.w == len(v)
        multipliers = limbs([x*U//1 for x in v])
        z = np.empty_like(self.a)
        lib.colscale(self.size,self.w,addr(self.a),addr(multipliers),addr(z))
        return Mat(z,self.e*max(map(abs,v)) + (self.norm+bound(self.size))/U)

    def pairing(self,other,diag=False,upper_self=None,upper_other=None):
        assert self.n==other.n
        z = np.zeros((self.w,1 if diag else other.w,2),np.int64)
        lib.pairings(self.n,self.w,other.w,addr(self.a),addr(other.a),addr(z),int(diag))
        a=self.norm if upper_self is None else upper_self
        b=other.norm if upper_other is None else upper_other
        err=self.e*(b+other.e)+other.e*a + Q(bound(z.size//2)*self.n,U)
        return unpack(z),up(err)

    def take(self,h):
        return Mat(self.a[:,:h].copy(),self.e)


class Engine:
    def __init__(self,base,dim):
        self.dim=dim
        self.large=dim==1573
        ds,w,bits = read_long(base) if self.large else read_small(base,dim)
        assert sum((2*i+1)*d for i,d in enumerate(ds)) == dim
        assert 0<min(ds)<=max(ds)<=43
        assert sum(ds)<=221
        self.ds=ds
        self.k=OLD if self.large else K
        self.plans={}
        self.dsarr=np.array(ds,np.int32)
        indices=np.array(list(w),np.int32)
        assert all(a.shape==(ds[i],ds[j]) for (i,j),a in w.items())
        arr=limbs([(int(x)*U)>>bits for k in w for x in w[k].flat])
        self.tbl=lib.new_tensor(len(ds),addr(self.dsarr),addr(indices),len(w),addr(arr))
        total=0
        self.dims={}
        for s,e in product(range(len(ds)*2-1),(-1,1)):
            n=len(fold(ds,s,e)[0])
            self.dims[s,e]=n
            total+=(2*s+1)*n
        assert total==dim**2

    def __del__(self):
        if getattr(self,"tbl",None):
            lib.drop_tensor(self.tbl)

    def get(self,t,s,r):
        # t is the output spin. The same plan acts backwards on left vectors.
        if (t,s,r) not in self.plans:
            key,co=plan(self.ds,self.large,s,t,r)
            self.plans[t,s,r]=(key,limbs(co))
        return self.plans[t,s,r]

    def expand(self,s,e,x):
        a,b,z=fold(self.ds,s,e)
        assert len(a)==x.n
        out = np.zeros((labels(self.ds,s)[1],x.w,2),np.int64)
        scale = encode(isqrt(U*U//2))
        lib.compact(len(a),x.w,addr(out),addr(x.a),addr(a),addr(b),addr(z),addr(scale),1)
        return Mat(out,x.e+2*(x.norm+bound(x.size))/U)

    def dense(self,s,e):
        off,n=labels(self.ds,s)
        rows=[]
        for (i,j) in off:
            for a,b in product(range(self.ds[i]),range(self.ds[j])):
                if (i,a)>(j,b) or ((i,a)==(j,b) and e!=(-1)**s):
                    continue
                rows.append((i,j,a,b,0 if (i,a)==(j,b) else e*(-1)**(i+j-s)))
        size=len(rows)
        assert size==self.dims[s,e]
        idx=np.array(rows,np.int32)
        key,co=self.get(s,s,0)
        roots=limbs([isqrt(2*U*U),isqrt(U*U//2)])
        a=np.zeros((size,size),np.int64)
        lib.dense(self.tbl,size,addr(idx),len(key),addr(key),addr(co),addr(roots),addr(a))
        assert max(abs(int(a.min())),int(a.max()))<2**51
        return a

    def op(self,x,trans,adj=False):
        t,s,r=trans
        key,co=self.get(t,s,r)
        n=labels(self.ds,t if adj else s)[1]
        m=labels(self.ds,s if adj else t)[1]
        assert x.n==n and m
        z=np.zeros((m,x.w,2),np.int64)
        lib.apply(self.tbl,len(co),addr(key),addr(co),int(adj),x.w,addr(x.a),addr(z))
        # See the derivation in README. Each true contraction has
        # operator norm <=1.011, by the independent ordinary checks.
        err=Q(1011,1000)*x.e+Q(5*10**6*bound(m*x.w),U)*(1+x.max)
        return Mat(z,err)

    def T(self,s,x,adj=False):
        return self.op(x,(s,s,0),adj)

    def contract(self,s,ell,k,x,adj=False):
        # Distinct paths of a rotational scalar. Start on the right for
        # a column and on the left for its dual. Multiply one site at a time.
        rec=recipes(self.large,s,ell,k)
        cache0={():x}
        def apply(path):
            if path not in cache0:
                cache0[path]=self.op(apply(path[:-1]),path[-1],adj)
            return cache0[path]
        acc=[]
        for path,w in rec:
            y=apply(path if adj else tuple(reversed(path)))
            acc.append((Q(w,U),y))
        z=linear(acc)
        # Covers coefficient rounding and all omitted vanishing paths.
        z.e+=up(Q(1<<23,U)*(1+x.norm+x.e))
        return z


def test():
    import random
    rng=random.Random(5712)
    n=30000
    x=[rng.randrange(-29*U,29*U) for _ in range(n)]
    y=[rng.randrange(-100*U,100*U) for _ in range(n)]
    for i,v in enumerate((0,1,-1,1<<63,-1<<63,1<<64,-1<<64,1+U,-1-U)):
        x[i]=v
    a,b=limbs(x),limbs(y)
    z=np.empty_like(a)
    lib.testprod(n,addr(a),addr(b),addr(z))
    assert unpack(z).tolist()==[u*v//U for u,v in zip(x,y)]
    r,m=raw_norm(z)
    assert sum(v*v for v in unpack(z))<=r*r*U*U and m*U==max(map(abs,unpack(z)))
    print("fixed product and norm tests passed",n)

