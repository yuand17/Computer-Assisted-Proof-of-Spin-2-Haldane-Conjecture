from fractions import Fraction
from math import comb
import sys
sys.path[:0]=['workers/review','workers/local','workers/relay2']
from stationary_recheck import form,one
from magnetic import magnetic,valid
from angular import tensor
d,b=tensor()
cnt=0
for i,j in b:
    c=one(i,j)
    for m in range(-2,3):
        T=magnetic(i,j,2,m)
        for q in range(-j,j+1):
            if abs(q+m)>i: continue
            a=form(i,j).get((m+2,q+j),0)
            u=Fraction(a*abs(a)*comb(4,m+2)*comb(2*j,j+q),
                       comb(2*i,i+q+m)*(2*i+1)*c)
            assert u==T.get(q,0)/Fraction(5), (i,j,m,q)
            cnt+=1
print('PASS: exact signed squares agree for',len(b),'directed legs and',cnt,'magnetic entries.')
