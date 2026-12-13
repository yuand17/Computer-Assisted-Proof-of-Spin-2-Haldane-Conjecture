"""Independent rational audit of the inequalities in Haldane/Certificates/Case*.lean.
Run without python -O. Reads only the three UTF-8 Lean files; does not import the generator.
"""
import ast
from fractions import Fraction as Q
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("Checks require assertions")
M = 10**15
checks = fallbacks = 0

def exponential(v):
    """Positive Taylor terms through degree 88, then geometric control. Reciprocate if v<0."""
    x = abs(v)
    t = s = Q(1)
    for k in range(1, 89):
        t *= x / k
        s += t
    assert x < 90
    high = s + t * x / 89 / (1 - x/90)
    return (s, high) if v >= 0 else (1/high, 1/s)

def low(x): return exponential(Q(x))[0]
def high(x): return exponential(Q(x))[1]

def multiply(a,b):
    """An integer lies in [a[0], a[1]] times 2^a[2]; round outwards."""
    u, v = a[0]*b[0], a[1]*b[1]
    k = max(0, v.bit_length()-192)
    return u >> k, -((-v) >> k), a[2]+b[2]+k

def power(x,a):
    assert x >= 0 and a >= 0
    t, s = (x,x,0), (1,1,0)
    while a:
        if a & 1:
            s = multiply(s,t)
        t = multiply(t,t)
        a >>= 1
    return s

def compare(x,a,y,b):
    """Require (x/M)^a <= (y/M)^b; no logarithms, roots or library floats."""
    global checks, fallbacks
    checks += 1
    l = multiply(power(x,a), power(M,max(0,b-a)))
    r = multiply(power(y,b), power(M,max(0,a-b)))
    if l[1] << max(0,l[2]-r[2]) <= r[0] << max(0,r[2]-l[2]):
        return
    fallbacks += 1
    assert x**a*M**max(0,b-a) <= y**b*M**max(0,a-b)

def inverse(p,c,u,g):
    assert 0 < g <= M and 0 < u and (u == 3*g and u < 3*M or c <= g)
    assert Q(M*M + u*g, (M+u)**2) <= Q(p,M)

def cross(w,W,p,s,c,X,row):
    u,g,a,d,b,k = row
    inverse(s,c,u,g)
    compare(a,w,g,2*W-w)
    compare(k,w,p,W)
    assert M*M + u*g <= d*M and b > 0
    compare(d,W,b,w)
    assert Q(X,M) <= Q(k,b)*(1 + Q(u*g, M*M)*Q(a,g))

def direct(w,W,p,c,X,row):
    u,g,a,b = row
    inverse(p,c,u,g)
    compare(a,w,g,2*W-w)
    compare(g,W-w,b,w)
    assert Q(X,M) <= (1 + Q(u*a,M*M)) / (1 + Q(u*b,M*M))**2

def parse(s):
    assert re.fullmatch(r'[\d\s⟨⟩\(\)\[\],]+',s)
    obj = ast.literal_eval(s.replace("⟨","(").replace("⟩",")").strip())
    return obj

def scalar_start():
    a, b, heat = Q("0.00132"), Q("0.000261"), Q("67.3")
    assert heat*low(-8*a) > 1
    x = high(448*a)*(1+(heat*high(-8*a)-1)*high(Q(-440,112)))
    y = low(448*b)*(1+96*low(Q(-896,312)))
    assert x**39 < y**28
    print("First pressure comparison at t=448: passed")
    return b

def run(case, parameters, deficit):
    n,v,d,t,B,V,p,s,start = map(Q, parameters.split())
    excess = high(t*d)*(1+v*high(-2*t/n))**2 - 1
    margin = (V - excess*high(t/n), 1/(1+excess*high((t-B)/n))**2-p,
              1/(high(2*B*d)*(1+v*high(-4*B/n))**2)-s)
    assert min(margin) > 0
    print("Case",case,"lower margins in millionths",[a*10**6//1 for a in margin])
    src = (Path(sys.argv[1])/"Haldane"/"Certificates"/f"Case{case}.lean").read_text(encoding="utf-8")
    initial, first, final = [parse(line) for line in re.findall(r"def \w+ : Point := (.*)",src)]
    assert initial == (n,p*M,s*M)
    entry = parse(",".join(re.search(r"entryOK initial start\n(.*?) = true",src,re.S)[1].splitlines()))
    w,P,S = initial
    W,p1,s1 = first
    assert w < W <= 2*w and W%2 == 0 and W == start and W < 6200
    cross(w,W,P,S,M,p1,entry[0])
    direct(w,W,S,M,s1,entry[1])
    cap,beta = map(int,re.search(r"theorem chain : Chain (\d+) (\d+) start finish",src).groups())
    z = B/start
    assert high(-z) <= Q(cap,M) and Q(beta,M) <= low(-z/6200)
    blocks = re.findall(r'private theorem block(\d+) : Chain (\d+) (\d+)\s+(⟨.*?⟩) (⟨.*?⟩) :=\s+checked_block (\[.*?\]) \(by decide \+kernel\)',src,re.S)
    assert list(map(int,re.findall(r"(?:refine|exact) block(\d+)",src))) == list(range(len(blocks)))
    point, steps, cover = first,0,[]
    for j,(idx,C,D,head,tail,body) in enumerate(blocks):
        assert (int(idx),int(C),int(D)) == (j,cap,beta)
        assert parse(head) == point
        for new,(X,Y,h,r,cx,cy,dt,ds) in parse(body):
            w,P,S = point
            W,p1,s1 = new
            assert 0 < P <= M and 0 < S <= M and w < W <= 2*w and W%2 == 0
            compare(cap,w,h,W)
            cross(w,W,P,S,M,X,cx)
            cross(w,W,S,P,cap,Y,cy)
            direct(w,W,X,h,p1,dt)
            direct(w,W,Y,M,s1,ds)
            if W >= 6200:
                assert 0 < r < M
                compare(r,1,beta,w)
                gap = Q(X,M)-Q(M*M+3*r*r,(M+3*r)**2)
                assert gap > 0
                cover.append((gap,w,W))
            steps += 1
            point = new
        assert point == parse(tail)
    assert point == final and point[0] >= 2000
    q = Q(1,1000)
    assert Q(min(point[1:]),M) >= (1+q*q/3)/(1+q)**2
    assert high(Q("8.005")) < 3000 and q**3 < Q("0.006")**4
    assert Q("8.005") - Q("1.001") - Q("0.006")/2 > 7
    assert z*point[0] < 41085 < 7*6200
    g,w,W=min(cover)
    print("Blocks",len(blocks),"steps",steps,"width",point[0],"B",z*point[0],"strict covers",len(cover))
    print("Minimum X - P(3r/M) rounded down to 1e-12:",g*10**12//1,"units, w,W =",w,W)
    return 2*deficit-d

data=["312 96 0.000392 966 1210 24.11 0.445 0.387 452",
      "624 24.11 0.000210 1528 2184 10.65 0.572 0.399 838",
      "1248 10.65 0.000100 2596 4114 6.12 0.664 0.438 1632"]
deficit=scalar_start()
for case,row in enumerate(data,1):
    deficit=run(case,row,deficit)
    print("Deficit threshold",deficit)
assert deficit == 0
print("Power comparisons",checks,"exact fallbacks",fallbacks)
print("All finite inequalities passed.")
