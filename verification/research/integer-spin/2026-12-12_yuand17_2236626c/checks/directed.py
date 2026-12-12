"""Outward real powers for the spin-two audit, using integer series.

All rational arguments and outputs are exact. Internal core intervals are
in units of 1/B. The text audit gives the remainder bounds. No binary
floating point is used for any comparison. Do not run under python -O.
"""
from fractions import Fraction as F
from math import isqrt
if not __debug__:
    raise RuntimeError("Enable assertions")
B = 1 << 100

def floor(x):
    return x.numerator * B // x.denominator

def ceil(x):
    return -floor(-x)

def hi(x):
    return F(ceil(x), B)

def lo(x):
    return F(floor(x), B)

def updiv(n, d):
    return -((-n)//d)

def log2base(x):
    """ln x on 1 <= x <= 2, via 34 odd powers, integer endpoints."""
    assert 1 <= x <= 2
    z = F(x-1, x+1)
    a, b = floor(z), ceil(z)
    c, d = a*a//B, updiv(b*b,B)
    L = H = 0
    for j in range(1,68,2):
        L += 2*a//j
        H += updiv(2*b,j)
        a, b = a*c//B, updiv(b*d,B)
    return L, H + updiv(9*b,4*69)

L2,H2 = log2base(F(2))

def logI(x):
    x = F(x)
    assert x>0
    m = x.numerator.bit_length()-x.denominator.bit_length()
    x /= F(2)**m
    if x<1:
        x *= 2
        m -= 1
    l,h=log2base(x)
    return F(l+min(m*L2,m*H2),B), F(h+max(m*L2,m*H2),B)

def expI(x):
    x=F(x)
    if x<0:
        l,h=expI(-x)
        return lo(1/h),hi(1/l)
    m=0
    while x>F(1,8):
        x/=2
        m+=1
    a,b=floor(x),ceil(x)
    l=h=L=H=B
    for j in range(1,21):
        l,h = l*a//(B*j),updiv(h*b,B*j)
        L,H=L+l,H+h
    H += updiv(2*h*b, B*21)
    for _ in range(m):
        L,H=L*L//B,updiv(H*H,B)
    return F(L,B),F(H,B)

def powI(x,k):
    x,k=F(x),F(k)
    assert x>=0 and k>0
    if x==0:
        return F(0),F(0)
    if k.denominator==1 and k<32:
        v=x**int(k)
        return lo(v),hi(v)
    if k==F(1,2):
        y=isqrt(floor(x)*B)
        assert F(y,B)**2<=x
        return F(y,B),F(1+isqrt(ceil(x)*B),B)
    l,h=logI(x)
    return expI(k*l)[0],expI(k*h)[1]

def U(x,k):
    return powI(x,k)[1]

def D(x,k):
    return powI(x,k)[0]

def expup(x):
    return expI(x)[1]

def odds(p):
    assert F(1,2)<p<=1
    y=D(2*p-1,F(1,2))
    return hi((1-y)/(1+y))

def out(x, digits=12):
    """Enclose x in the last decimal unit. Diagnostic display only."""
    x=F(x)
    m=10**digits
    a=x.numerator*m//x.denominator
    return f"{a//m}.{a%m:0{digits}d}"
