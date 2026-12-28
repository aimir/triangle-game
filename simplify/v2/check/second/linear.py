# exact check of the linear conditions (A:cond) and comparison of table.txt with the table in the paper
from fractions import Fraction as F
import re,sys
rows=[l.split() for l in open('../table.txt') if l.strip()]
tex=open('../../sqrt2.tex').read()
tt=[re.sub(r'\\\\.*','',l).split('&') for l in tex.splitlines() if re.match(r'^\d+\.\d+&',l)]
assert len(tt)==len(rows)==19
print('table in paper == table.txt :', all([F(a) for a in r]==[F(b) for b in s] for r,s in zip(rows,tt)))
# 1/sqrt6 upper bound
up=F(4082482905,10**10); lo=F(4082482904,10**10); assert up*up>F(1,6)>lo*lo
for i,r in enumerate(rows):
    v=[F(a) for a in r]
    for nm,(K,om,al,a1,ga,l,z) in (('a',v[1:8]),('b',v[8:15])):
        s=al-om-l*up
        ok=[min(K,om,al,a1,ga,l,z)>=0,K>=al,s>=a1,s>=(K-al)/2,ga+2*a1<=1,a1>0,l+om*z>0]
        print(i+1,nm,ok, 's-a1=%.3g s-(K-al)/2=%.3g 1-ga-2a1=%.3g'%(s-a1,s-(K-al)/2,1-ga-2*a1), '' if all(ok) else '<<<<<')
