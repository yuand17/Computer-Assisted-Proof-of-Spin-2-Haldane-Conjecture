"""Independent full-sector interval moments for the symmetric D111 tensor.

Run python -B small_moments.py in this directory, one BLAS thread.
No eigenbasis, exterior root estimates or floating arithmetic in bounds.
No file output. A failure at any assertion invalidates that run.
"""
from pathlib import Path
from hashlib import sha256
from functools import cache
from time import perf_counter
from math import comb,isqrt
import sys,os,psutil,json
from stationary_recheck import form,one
from integer_ball import Ball,Z,B,F,np,size,ceildiv
if not __debug__:raise RuntimeError("Enable assertions")
SRC=Path(__file__).resolve().parents[2]/"checks"/"p111_36.json"
K=F("4.76124821542906")
LENGTHS=(12,14,16,18,20,24,28,32,36,38)
clock=perf_counter()
def show(*args):print(round(perf_counter()-clock,3),*args,flush=True)
def peak():return getattr(psutil.Process().memory_info(),"peak_wset",None)

def read():
    raw=SRC.read_bytes();show("sha256",sha256(raw).hexdigest())
    assert sha256(raw).hexdigest()=='b3f692ac5acf3d5f166ab1f944e1dd66daff2c23f84f9aa4c46ae0ce1014dbc1'
    a=json.loads(raw)
    d={int(i):int(v) for i,v in a["d"].items()}
    b={}
    for p,M in a["b"].items():
        i,j=map(int,p.split("."))
        assert i<=j and abs(i-j)<=2<=i+j
        t=np.array(M,dtype=object)
        assert t.shape==(d[i],d[j]) and all(isinstance(x,int) for x in t.flat)
        b[i,j]=t
        if j==i:assert np.array_equal(t,t.T)
        else:b[j,i]=(-1)**(i+j)*t.T
    assert sum((2*j+1)*v for j,v in d.items())==111
    return d,b

def roundroot(r):
    assert r>=0
    return isqrt(r.numerator*Z**2//r.denominator)

def fixed(r):
    return Ball.raw(int(F(r)*Z),1)

@cache
def g(i,j,s):
    return sum(F(comb(i+j-s,j+q)**2,comb(2*i,i+q+s)*comb(2*j,j+q)) for q in range(-j,i-s+1))

normleg=cache(one)
@cache
def ang(i,j,k,l,s):
    # Endpoint of the raw highest-weight action.
    a=0
    for h in range(5):
        q=2-j-h
        if -l<=q<=k-s:
            a+=comb(4,h)*form(i,k).get((h,k+q+s),0)*form(j,l).get((h,l+q),0)*comb(k+l-s,l+q)
    r=g(i,j,s)/g(k,l,s)/(normleg(i,k)*normleg(j,l)*(2*i+1)*(2*j+1)*2**192)
    return a,r

def basis(d):
    pairs=[(i,a) for i in d for a in range(d[i])]
    blocks={}
    for s in range(2*max(d)+1):
        for e in (-1,1):
            labels={}
            for i,a in pairs:
                for j,b in pairs:
                    if (i,a)>(j,b) or not abs(i-j)<=s<=i+j:continue
                    if (i,a)==(j,b) and e!=(-1)**s:continue
                    labels[i,j,a,b]=len(labels)
            if labels:blocks[s,e]=labels
    assert sum((2*s+1)*len(m) for (s,e),m in blocks.items())==111**2
    return blocks

def transfer(p,lab,b):
    s,e=p
    def extend(i,j,a,x):
        y=[(i,j,a,x,1)]
        if (i,a)!=(j,x):y.append((j,i,x,a,e*(-1)**(i+j-s)))
        return y
    rows=[extend(*x) for x in lab]
    T=np.zeros((len(rows),len(rows)),dtype=object)
    for r,A in enumerate(rows):
        for t,H in enumerate(rows):
            val=0
            for i,j,a,x,f in A:
                for k,l,c,y,u in H:
                    if (i,k) not in b or (j,l) not in b:continue
                    h,v=ang(i,j,k,l,s)
                    m=f*u*h*b[i,k][a,c]*b[j,l][x,y]
                    if m:
                        w=roundroot(v*(m*m)/(len(A)*len(H)))
                        val+=w if m>0 else -w
            T[r,t]=val
    assert np.array_equal(T,T.T)
    return Ball.raw(T,4*len(T))

def casimir(p,m):
    s=p[0]
    a=[F(i*(i+1)+j*(j+1),2)-F(s*(s+1),4) for i,j,_,_ in m]
    x=np.array([int(t*Z/2) for t in a],dtype=object)
    assert all(2*v==t*Z for t,v in zip(a,x))
    return Ball.raw(x[:,None]+x[None,:]-6*Z)

def blocks(d,b):
    M=basis(d)
    T={p:transfer(p,m,b) for p,m in M.items()}
    C={p:casimir(p,m) for p,m in M.items()}
    J={};to={p:[] for p in M}
    for p,m in M.items():
        s,e=p
        for q,n in M.items():
            t,z=q
            if e!=-z or abs(s-t)>1 or s+t==0:continue
            y=[];r=[];c=[]
            for key,a in m.items():
                if key not in n:continue
                i,j,_,_=key
                if s==t:h=int(F((i*(i+1)-j*(j+1))*Z,2*s*(s+1)))
                else:
                    w=max(s,t)
                    h=-roundroot(F(((i+j+1)**2-w*w)*(w*w-(i-j)**2),4*w*w*(4*w*w-1)))
                if h:
                    y.append(h);r.append(a);c.append(n[key])
                else:assert s==t and i==j
            if y:
                assert len(set(r))==len(set(c))==len(y)
                J[p,q]=((np.array(r),np.array(c)),Ball.raw(np.array(y,dtype=object),1+isqrt(len(y)-1)),(len(m),len(n)))
                to[p].append(q)
    for p,q in J:assert (q,p) in J
    return T,C,J,to

def factor(s,t):
    if s==t:return s*(s+1)
    return (s+1)*(2*s+3) if t>s else s*(2*s-1)

def zz(i,j,m):
    if abs(m)>min(i,j):return 0
    return m*abs(m) if i==j else max(i,j)**2-m*m
def pp(i,j,m):
    if abs(m)>j or abs(m+1)>i:return 0
    if i==j:return (j-m)*(j+m+1)
    if i>j:return -(j+1+m)*(j+2+m)
    return (j-m)*(j-m-1)
@cache
def rec(s,t,u,v):
    m=s if s==t else 0
    z=zz(s,t,m)
    assert z>0
    # Signed squared magnetic factors.
    g=zz(s,u,m)*zz(u,v,m)*zz(v,t,m)
    h=pp(s,u,m-1)*zz(u,v,m-1)*pp(t,v,m-1)
    k=pp(u,s,m)*zz(u,v,m+1)*pp(v,t,m)
    def root(a,b):
        return (1 if a>0 else -1)*roundroot(F(abs(a),b))
    return Ball.raw(root(g,z)+root(h,4*z)+root(k,4*z),3)

def tiles(T,C,J,to):
    def left(p,q,X):return X.diag(*J[p,q])
    def right(X,p,q):return left(q,p,X.T).T
    def couple(X,p):
        h=C[p]*X[p]
        for q in to[p]:
            h=h-right(left(p,q,X[q]),q,p)*factor(p[0],q[0])
        return h
    T2={p:x@x for p,x in T.items()}
    H={p:couple(T2,p) for p in T}
    V={p:couple(H,p) for p in T}
    G={(p,q):left(p,q,T[q])-right(T[p],p,q) for p,q in J}
    show("T2 B V and vector commutators",peak())
    W={}
    for p in T:
        x=T[p]
        L=Ball.raw(np.zeros_like(x.d[0],dtype=object))
        for q in to[p]:L=L+right(G[p,q],q,p)*factor(p[0],q[0])
        h=L@H[p]
        for q in to[p]:
            U=Ball.raw(np.zeros_like(G[q,p].d[0],dtype=object))
            for u in to[q]:
                for v in to[p]:
                    if (u,v) not in J:continue
                    r=rec(q[0],p[0],u[0],v[0])
                    U=U+(right(G[q,u],u,v)@G[v,p])*r
            h=h-(G[p,q]@U)*factor(p[0],q[0])
        W[p]=h+h.T
    show("W",peak())
    B={}
    for p,x in T.items():
        y=T2[p];h=H[p]
        B[p]=h+y*fixed(K)
        V[p]=V[p]+h*fixed(2*K)+y*fixed(K*K)
        W[p]=W[p]+(h@x+x@h)*fixed(2*K)+(y@x)*fixed(2*K*K)
    return B,V,W

def moments(T,B,V,W,lengths):
    out={n:[Ball.integer(0) for _ in range(3)] for n in lengths}
    for p,x in T.items():
        s,e=p
        b=B[p]
        P={1:x};D={1:b}
        def power(i):
            if i not in P:
                k=i//2
                P[i]=power(k)@power(i-k)
            return P[i]
        def deriva(i):
            if i not in D:
                k=i//2
                z=power(i-k)@deriva(k)
                D[i]=z+(z.T if i==2*k else deriva(i-k)@power(k))
            return D[i]
        for n in lengths:
            u=n//2-1
            t=power(u);a=power(u-1);z=power(u+1)
            y=b@a
            h=t@t
            q=z.dot(z)
            m=b.dot(h)*n
            f=V[p].dot(h)+W[p].dot(t@a)
            vv=(f+deriva(u).dot(y)*2-y.T.dot(y))*n
            for i,y in enumerate((q,m,vv)):
                out[n][i]=out[n][i]+y*(2*s+1)
        show("completed",p,len(x.d[0]),peak())
    return out

def finish(out):
    density=K-F("4.795")
    for n,(q,m,f) in sorted(out.items()):
        q0,q1=q.interval()
        m0,m1=m.interval()
        f0,f1=f.interval()
        assert q0>0 and m1<0 and f0>0
        a=m0/q0;b=m1/q1
        v=f1/q0-b*b
        assert a<=b<0 and v>0
        a=F(a*10**10//1,10**10)
        b=F(-(-b*10**10//1),10**10)
        v=F(-(-v*10**12//1),10**12)
        assert v*n*n<1
        z=1-v*n*n
        c=F(isqrt(z.numerator*10**20//z.denominator),10**10)
        assert c>0 and c*c<=z
        margin=1+c-n*(b-n*density)
        assert margin>0
        lo=a-(1-c)/n
        density=max(density,lo/n)
        print("verified",n,a,b,v,c,"margin",float(margin),"shifted floor",float(lo),
              "widths",*[float(y.interval()[1]-y.interval()[0]) for y in (q,m,f)],flush=True)
        if n==36:assert lo>=F("-.08133675165")
        if n==38:assert lo>F("-.083233127")

def main():
    assert all(os.environ.get(k)=="1" for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"))
    show("pid,available",os.getpid(),psutil.virtual_memory().available)
    assert psutil.virtual_memory().available>3*2**30
    d,b=read();T,C,J,to=blocks(d,b)
    show("blocks",len(T),len(J),peak())
    B,V,W=tiles(T,C,J,to)
    out=moments(T,B,V,W,LENGTHS)
    finish(out)
    show("complete",peak())
if __name__=="__main__":main()
