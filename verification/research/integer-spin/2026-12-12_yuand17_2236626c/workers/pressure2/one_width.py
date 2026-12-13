"""One-size pressure check. Unit exchange, shifted K as in PRESSURE.md.

No arguments: rational arithmetic from the three explicit auxiliary bounds
and the proposed neutral / charged intervals in the two eight-site records.
With --physical also check just the 57 required momentum blocks using the
independent lattice and Schur verifier. No other physical matrix is needed.
"""
from fractions import Fraction as F
from math import ceil
from pathlib import Path
import json, sys
if not __debug__:
    raise RuntimeError("Enable assertions")
assert set(sys.argv[1:]) <= {"--physical"}
ROOT=Path(__file__).resolve().parents[2]
SRC=ROOT/"workers"/"sources"
ANGLES={0:1,6:12,10:20,12:12,15:15}
K=F("4.76124821542906")
CUT=F("-35.5")-F(1,2**20)
G=10**24

def ex(x):
    # Intervals from degree 160 at |x| <= 32. The tail is < 2 next terms.
    x=F(x)
    assert abs(x)<=32
    s=t=F(1)
    for j in range(1,161):
        t=t*abs(x)/j
        s+=t
    hi=s+2*t*abs(x)/161
    a,b=(1/hi,1/s) if x<0 else (s,hi)
    return F((a*G)//1,G),F(ceil(b*G),G)

def rows(m):
    rec={}
    for line in (SRC/f"eight_m{m}.txt").read_text("utf-8-sig").splitlines():
        if not line.startswith("{"):
            continue
        r=json.loads(line)
        h,k=r["angle"],r["k"]
        assert r["mag"]==m
        if m and h==0:
            continue
        assert (h,k) not in rec
        rec[h,k]=r
    return rec

def charge(m):
    rec=rows(m)
    if "--physical" in sys.argv:
        # Installs strict shape checks and handles both SciPy cg signatures.
        from small_seams import a
        data=a.words(8,m)
        piv,margin=a.choose(8,m,data,a.CUTS[8])
        assert margin>0 and a.CUTS[8]-a.OUTER==CUT
        counts=0
        guard=F(1000)
    out={h:[] for h in ANGLES}
    for h in ANGLES:
        if m and h==0:
            continue
        dim=0
        for k in range(8 if m else 5):
            row=rec.pop((h,k))
            low=row["low"]
            if "--physical" in sys.argv:
                ids,x,y=a.matrix(8,data,k,h)
                assert len(ids)==row["dim"] and len(low)<len(ids)-1
                guard=min(guard,a.rank_bound(x,y,a.np.isin(ids,piv),8,len(low)))
                a.check_low(x,y,low,8)
                counts+=1
            r=[(F(l,10**9),F(v,10**9)) for l,v in low]
            assert all(l<=v<CUT for l,v in r)
            assert all(r[i-1][1]<r[i][0] for i in range(1,len(r)))
            d=1 if m or k in (0,4) else 2
            dim+=d*row["dim"]
            out[h].extend(r*d)
        assert dim==[38165,37080][m]
    assert not rec
    if "--physical" in sys.argv:
        assert guard>0 and counts==[25,32][m]
        print(m,"checked blocks",counts,"positive minor",margin,
              "minimum Schur margin times 1e8 >",int(guard*10**8)-1,flush=True)
    return out

def seam():
    neutral,one=charge(0),charge(1)
    a,b,c=sorted(neutral[0])
    assert a[1]<b[0] and b[1]<c[0]
    # Use E_m >= E_0+2m^2/8 at zero twist and spin nesting.
    assert a[0]+F(1,4)>a[1]
    assert a[0]+1>b[1] and a[0]+F(9,4)>c[1]
    f=0
    tail=ex(-8*(8*K+CUT))[1]
    for h,w in ANGLES.items():
        # Only slots at zero twist whose contribution bounds omitted charges.
        optional=([b,c]*2 if h==0 else [])+[c,c]
        low=neutral[h]+2*one[h]+optional
        assert len(low)<5**8
        top=sum(ex(-8*(8*K+l))[1] for l,r in low)+(5**8-len(low))*tail
        f+=w*top/60
        print("angle",h,"F8 upper in 1e-10",ceil(top*10**10))
    print("A8 upper in 1e-10",ceil(f*10**10))
    assert f<F("1.911")

def pressure():
    # Exactly the output assumptions of warm_compression.py.
    l,u,v=map(F,("1.01626","1.016267",".000097"))
    h,y,g=map(F,("1.0182",".966",".969"))
    a=F("1.911")
    assert l>y and h**8+y**8>a and u+v/(l-y)<h
    assert l**8+g**8>a
    c=F("4.7")
    t=F(2,75)
    z=t-8*c*(1/(1-t*t/2)-1)
    q,r=F(".9868"),F(".003")
    assert c*c>22 and z>0 and 1/(1+z+z*z/2)<q and ex(-224*t)[1]<r
    den=1-q**224*(3+2*r/(1-r))
    top=h**224+a*g**216
    assert den>0
    W=top/den
    print("F224(8) upper in 1e-8",ceil(W*10**8))
    assert W<F("67.3")
    A,C=F(".00132"),F(".000262")
    Y=ex(462*A)[1]*(1+(F("67.3")*ex(-8*A)[1]-1)*ex(F(-908,224))[1])
    # v < 93 iff exp(-462 C)*Y^(3/2) < 1+93 exp(-924/336).
    print("F224(462) upper in 1e-8",ceil(Y*10**8))
    assert Y>0 and ex(-462*C)[1]**2*Y**3 < (1+93*ex(F(-924,336))[0])**2
    print("PASS one width: v336 < 93 at 462")

def floor224():
    # Reuse the incoming x158/158 >= -0.000037. Genuine moment boxes still required.
    delta=224*(K-F("4.76124819623059"))
    for y in map(F,("-.008288","-.00132")):
        a=delta-y
        d=F(2,224)
        assert a*(a-d)<0
        w=F("-.000599") if 2*a<d else F("-.00059")
        b=a*(a-d)*F("1.017")+(2*a-d)*w+F(".000006422")
        assert b<0
        print("224 at",y,"B upper in 1e-12",ceil(b*10**12))

if __name__=="__main__":
    floor224()
    seam()
    pressure()
