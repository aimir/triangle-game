# Test of the two inequalities behind Lemma 2 (exact fractions / dynamic programming). Not part of the proof.
import random
from fractions import Fraction as Fr
from functools import lru_cache
from math import exp
random.seed(1)
# 1. One step: E[prod after] <= prod before, for random survival numbers, targets and subsets hit.
worst=Fr(0)
for _ in range(20000):
    m=random.randint(2,7); f=random.randint(1,m); th=Fr(random.randint(1,40),10)
    a=b=Fr(1); after=[]
    for _ in range(f):
        pi=Fr(random.randint(1,20),20); sg=Fr(random.randint(1,20),20)
        a*=1+min(Fr(1),sg/pi)*th; after.append(1+min(Fr(1),sg/(pi*(1-Fr(1,m))))*th)
    P=Fr(1)
    for x in after: P*=x
    e=P*Fr(m-f,m)+sum(P/x for x in after)/m
    worst=max(worst,e/a)
print("largest ratio (must be <=1):",float(worst))
# 2. Best adversary against the event E: k vertices v_i, |A|=a, pair e=(i,w)=i*a+w. A claim is made at some v_i or some w, on any set R of
#    these pairs together with j<=2 further partners that do not matter.
def best(k,a,sig,Delta,steps):
    N=k*a; need=[sum(sig[i*a:i*a+a])+Delta for i in range(k)]
    lines=[[i*a+w for w in range(a)] for i in range(k)]+[[i*a+w for i in range(k)] for w in range(a)]
    def ok(op,pi,i):
        o=[e for e in range(i*a,i*a+a) if op>>e&1]
        return all(pi[e]<=sig[e] for e in o) and len(o)>=need[i]
    @lru_cache(None)
    def V(op,pi,done,left):
        done=tuple(done[i] or ok(op,pi,i) for i in range(k))
        if all(done): return Fr(1)
        if left==0 or any(not done[i] and bin(op>>(i*a)&((1<<a)-1)).count("1")<need[i] for i in range(k)): return Fr(0)
        r=Fr(0)
        for row in lines:
            for mask in range(1,1<<len(row)):
                R=[row[j] for j in range(len(row)) if mask>>j&1]; U=[e for e in R if op>>e&1]
                for j in range(3):
                    m=len(U)+j
                    if m<2 or not U: continue
                    q=tuple(pi[e]*(1-Fr(1,m)) if e in R else pi[e] for e in range(N))
                    r=max(r,(sum(V(op&~(1<<e),q,done,left-1) for e in U)+j*V(op,q,done,left-1))/m)
        return r
    return V((1<<N)-1,(Fr(1),)*N,(False,)*k,steps)
h,t=Fr(1,2),Fr(2,3)
for k,a,sig,D,st in [(2,2,(h,)*4,Fr(1),4),(2,2,(t,)*4,Fr(2,3),4),(1,3,(h,)*3,h,4),(1,3,(Fr(4,9),)*3,t,5),(1,4,(h,)*4,Fr(1),4),(2,2,(h,h,t,t),h,4)]:
    p=best(k,a,sig,D,st); bd=exp(-2*k*float(D)**2/a)
    print(f"k={k} |A|={a} targets {[str(x) for x in sig]} Delta={D}: best adversary {float(p):.4f}, bound {bd:.4f}",("ok" if p<=bd else "VIOLATED"))
