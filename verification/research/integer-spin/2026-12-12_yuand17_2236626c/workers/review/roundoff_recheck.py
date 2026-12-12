"""Conservative rational recomputation of dense and digit error budgets."""
from fractions import Fraction as F
from math import ceil
if not __debug__:raise RuntimeError("Enable assertions")

def dense():
    n=17000
    U=F(1,2**53)
    def gamma(k):return k*U/(1-k*U)
    # Even 100 norms and auxiliary residual computations are allowed.
    Z=1+F("1e-5")
    assert (1+gamma(2*n*n))**100<Z
    # Uniform entry perturbations, operation rounds, two summands, sign,
    # and orbit size multiplier. 17 and 2 bound true angular/leg moduli.
    f=F(1,2**49)
    a=(17+f)*(2+f)**2*(1+gamma(10))*(1+f)-68
    assert 4*a<F("4e-12")
    EA=n*F("4e-12")
    assert EA<F("1e-7")
    A,V,L,E=(F(v)*Z for v in (25,6,150,5))
    under=F("1e-180")
    Gram=F(".05")*Z+gamma(2*n+4)*(E*E+4)+under
    assert Gram<F(".051")
    norm=F("1.026");pinv=F("1.027")
    assert norm**2>1+Gram and pinv**2*(1-Gram)>1 and norm*pinv<F("1.07")
    er=gamma(2*n+8)*(A*E+F("1.001")*E)+EA*norm+under
    assert pinv*(F("1e-8")*Z+er)<F("1e-6")
    assert pinv*(F(".009")*Z+er)<F(".01")
    eM=EA+gamma(40)*(A+E*V)+under
    assert eM<F("2e-7")
    q=F(".844");eQ=abs(F(0.844**2)-q*q)
    # Overbound the unknown symmetric triangle by twice, not sqrt(2).
    eR=2*(gamma(2*n+10)*(A*A+L*L+n*q*q)+n*eQ)+under
    assert eR<F("5e-7")
    assert (F(".845")-eM)**2>q*q+F("1e-6")*Z+eR
    print("dense true bounds",*[float(x) for x in (4*a,EA,Gram,er,eM,eR)])

def digits():
    D=2**20
    assert (5*221+20)*D*D<2**53
    assert (221*221)*D*D<2**63
    u=F(1,D**4)
    tail=3*221*F(1,D**5)+u*(1+F(1,D))/2
    assert tail<2*u
    assert F(1,2**110)+2*F(1,2**128)+u<2*u
    assert F(1,2**110)+1000*F(1,2**128)+u<2*u
    delta=F("3e-21")
    assert 1573*2*u<delta
    # A letter maps each input rectangle to a distinct output rectangle.
    E=F("1e-18")
    assert 5*(4*5*delta+9*u)<E
    assert 5*(4*(3*delta+delta)+delta)<E
    l=F("1.01");K=F("4.762");h=F("13.5")
    def step(norm,error,mapnorm):
        return error*mapnorm+E*(1+norm+error)
    o=F("1.5")
    a=F("3e-18");b=F("8e-18");c=F("4e-17")
    bx=F("1e-16");tu=F("2e-16")
    assert step(l,delta,6)<a
    assert step(l*o,a,o)<b
    assert 3*step(l*3,a,3)<c
    assert c+K*b+delta+(o*l+b)*u<bx
    assert step(100,delta,o)<tu
    assert a+l*delta<F("5e-18")
    l0=F(".89")
    assert bx/l0+delta+l*delta+tu<F("5e-16")
    def pair(x,e,y,f):return x*f+y*e+e*f
    H=F("9.1")
    eL=pair(l,delta,h*l,bx)
    assert eL<2*bx
    ed=pair(l,delta,l,delta)
    assert ed<F("1e-20")
    eV=(9*pair(6*l,a,6*l,a)+2*K*pair(l,delta,H,c)
        +K**2*pair(o*l,a,o*l,a))
    inner=step(3*l,a,6)
    eW=(18*pair(3*l,a,18*l,inner)+4*K*pair(H,c,o*l,a)
        +2*K**2*pair(o*l,a,o*l,b))
    assert max(eV,eW)<F("1e-14")
    eC=eV/(2*l0)+eW/(2*l0**2)+eL/l0**2
    # Charges for measurement of approximate u,v have a constant part
    # even if either response is tiny. Charge that part to the 2e-14 term.
    offset=2*((h*l+bx)*delta/l0+(l+delta)*delta)+(l*delta+tu)*delta
    coeff=bx/l0+delta+delta*(l+o)+tu
    assert eC+offset<F("2e-14") and coeff<F("6e-16")
    print("measurement errors",*[float(x) for x in (ed,eL,eV,eW,eC,offset,coeff)])

if __name__=="__main__":
    dense();digits()
