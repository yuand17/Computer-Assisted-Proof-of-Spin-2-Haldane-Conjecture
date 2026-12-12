"""A one-sided quadratic test for the compressed physical pressure input.

No matrix arithmetic. The input bounds are checked in the separate
warm_compression.py and one_width.py --physical runs.
"""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Enable assertions")

def exponential(x):
    # exp(x) on [-6,6]. Terms after degree 23 use the geometric ratio |x|/25.
    x=F(x)
    assert abs(x)<=6
    s=u=F(1)
    for k in range(1,24):
        u=u*abs(x)/k
        s+=u
    t=s+u*abs(x)/24/(1-abs(x)/25)
    return (s,t) if x>=0 else (1/t,1/s)

def run():
    A,H,y=map(F,("1.911","1.0182",".966"))
    m0,m1,m2=map(F,("2.06297690","2.09653454","2.13083802"))
    b=m2-(H+y)*m1+H*y*m0
    assert 0<y<H and b<-F(4,10**7)
    print("signed form <=",b)
    def f(x):
        return x**28+(A-x)**28
    assert 0<y**8<H**8<A and H**8+y**8>A
    assert f(y**8)<f(H**8)
    scalar=f(H**8)
    c=F("4.7")
    u=F(2,75)
    z=u-8*c*(1/(1-u*u/2)-1)
    q=F(".9868")
    r=F(".003")
    assert c*c>22 and z>0 and 1/(1+z+z*z/2)<q
    assert exponential(-224*u)[1]<r
    den=1-q**224*(3+2*r/(1-r))
    assert den>0 and scalar<F("67.3")*den
    print("F224(8) upper in 1e-9",-((-10**9*scalar)//den))
    a,d=F(".00132"),F(".000262")
    Y=F("3.93553")
    g=F("67.3")*exponential(-8*a)[1]-1
    assert g>0 and exponential(462*a)[1]*(1+g*exponential(F(-908,224))[1])<Y
    assert exponential(-924*d)[1]*Y**3 < (1+93*exponential(F(-924,336))[0])**2
    print("F224(462)<3.93553 and v336<93, given the two energy caps")

if __name__=="__main__":
    run()
