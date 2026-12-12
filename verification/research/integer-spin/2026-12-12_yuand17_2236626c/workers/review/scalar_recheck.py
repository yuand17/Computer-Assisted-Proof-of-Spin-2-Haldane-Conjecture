"""Independent proof of the frozen scalar inequalities using signed
integer mantissas. Decimal proposes powers only. No other files needed.
"""
from fractions import Fraction as R
from decimal import Decimal as D, localcontext
from math import isqrt

if not __debug__:
    raise RuntimeError("Run without optimization")
S=10**22
B=164
def lo(x):
    return R((S*x)//1,S)
def hi(x):
    return -lo(-x)

def bound_pow(x,n,up):
    """A pair (i,k) denoting i*2**k below or above x**n."""
    assert x>0
    m=x.numerator.bit_length()-x.denominator.bit_length()-B
    x/=R(2)**m
    a=-(-x//1) if up else x//1
    def mul(m1,m2):
        z=m1[0]*m2[0]
        k=max(0,z.bit_length()-B)
        p=-(-z>>k) if up else z>>k
        return p,m1[1]+m2[1]+k
    acc=(1,0)
    cur=(a,m)
    while n:
        if n&1:
            acc=mul(acc,cur)
        n//=2
        cur=mul(cur,cur)
    return acc
def lte(a,b):
    d=a[1]-b[1]
    return (a[0]<<max(0,d))<=(b[0]<<max(0,-d))

def root(x,p):
    x=R(x)
    p=R(p)
    assert x>0 and p>0
    h,k=p.numerator,p.denominator
    if k==1:
        return lo(x**h),hi(x**h)
    if (h,k)==(1,2):
        a=isqrt((x*S*S)//1)
        return R(a,S),R(a+1,S)
    # Decimal is a proposal mechanism. Integer interval comparisons are
    # the only acceptance test for the power bounds.
    with localcontext() as ctx:
        ctx.prec=39
        m=int((D(x.numerator)/D(x.denominator))**(D(h)/D(k))*S)
    a,b=R(m-1,S),R(m+2,S)
    assert 0<a<b
    assert lte(bound_pow(a,k,True),bound_pow(x,h,False))
    assert lte(bound_pow(x,h,True),bound_pow(b,k,False))
    return a,b
def upl(x,p): return root(x,p)[1]
def dnl(x,p): return root(x,p)[0]
def q(x):
    assert R(1,2)<x<=1
    h=dnl(2*x-1,R(1,2))
    return hi((1-h)/(1+h))
def exp(x):
    """Upper for exp(x), x any rational."""
    x=R(x)
    m=0
    t=abs(x)
    while t>1:
        m+=1
        t/=2
    u=v=R(1)
    for i in range(1,29):
        u*=t/i
        v+=u
    y=hi(v+2*u*t/29) if x>=0 else hi(1/v)
    for _ in range(m):
        y=hi(y*y)
    return y

def tail(start,b,q0):
    assert start%2==0
    w=int(start)
    v=q0
    s=0
    limit=R(1,10)
    while v>limit:
        assert v<=R(1,4) and s<4000
        end=w+max(2,2*(w//(600 if v>R('0.165') else 80)))
        j=R(end,w)
        assert 1<j<=R(11,10)
        t=(1+dnl(v,2*j))/upl(1+v,2*j)
        assert t>R(9,16)
        v=upl(q(t),j)
        w=end
        s+=1
    u=2*limit/(1+limit)**2
    c=(2-u/2)**2 / (2*(1-2*u+u*u/2)**2)
    r=u*c
    assert 0<r<1 and c>=2
    return w,s,min(R(1,4),(1-r)/(1+r))*start/(w*b)

def mass(n,t,s):
    x=3*exp(-R(2*t,n))
    assert 0<x<1
    return hi(s/(1-x)),hi(s*x/(1-x))

def seed(n,t,d,k,j,st,cap=mass):
    b=t*k
    h=st(t)
    r,c=cap(n,t,h)
    D=exp(t*d)
    a=hi(D*(h*h+c*c/9)-1)
    m=hi(D*r*r-1)
    assert 0<a<m<1
    u=hi(max(upl(z,k) + upl(m-z,k)/dnl(3,k-1) if z else
             upl(m,k)/dnl(3,k-1) for z in [R(0),a]))
    ratio=1+1/(k-1)
    v=lo(u*dnl(u/m,ratio))
    vplus=hi(u*upl(u/m,ratio))
    S0=lo(1/(exp(2*b*d)*cap(n,2*b,st(2*b))[0]**2))
    assert R(5,8)<=S0<=1/(1+vplus)
    assert 9*(1+ratio)*vplus/u<2/(1+u)
    assert exp(b*d)*cap(n,b,st(b))[0]**2<R(16,9)
    y=q(S0*(1+v))
    low=dnl((1+v)/(1+u)**2,j)*(1+dnl(y,2*j))/upl(1+y*y,j)
    assert low>R(9,16)
    q0=max(q(low),upl(q(S0),j))
    w,steps,rate=tail(j*n,b,q0)
    print("N",n,"q ceiling*1e12",-(-q0*10**12//1),"terminal",w,steps,"rate",rate)
    return w,rate

def warm(g):
    return lambda t: 1+R("9.614")*exp(-(t-16)*g)
def child(n,A,s):
    t=R(9*n,8)
    h=s(t)
    c=mass(n,t,h)[1]
    a=hi(exp(t*A)*(h*h+c*c/9)-1)
    assert 0<a<1
    assert exp(2*n*A)*mass(n,2*n,s(2*n))[0]**2<R(16,9)
    def f(x):
        assert x>=t
        return 1+upl(a,x/t)
    print("child excess ceiling*1e12",-(-a*10**12//1))
    return f

def test():
    assert R("1.00539")**384*R("1.347116")<R("10.614")
    assert R(16,25)**11>R(9,16)**10
    two=seed(384,784,R('.000157'),R(17,10),R(534,384),warm(R('.0075')))
    assert two==(18444,R(15527367645,3383059594882576))
    assert two[1]>R('.000004589741093')
    for g,ends,lower in [('.020',[20716,4834,14336,73158,8832],'.000001339938661'),
                         ('.16',[20716,4718,13486,55634,8832],'.000001762002239')]:
        s=warm(R(g))
        A=2*R('.000119')
        value=R(1)
        for l,w in enumerate(ends):
            N=384<<l
            d=min(A,R('.000181') if l==0 else R('.000173')/2**l)
            end,rate=seed(N,676<<l,d,R(44,25),R(23,16),s)
            assert w==end
            value=min(value,rate)
            if d<A:
                s=child(N,A,s)
                value=min(value,R(1,8*N))
            A=2*(A-d)
        assert A==0 and value>R(lower)
        print("one with g",g,">",lower)
if __name__=="__main__":
    test()
