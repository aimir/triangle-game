# Check 2c: exact (rational nu and rational probabilities) optimal adversary, one vertex and two vertices jointly, small sizes.
# Two-vertex game: adversary chooses which v to hedge next and may delete from either U between hedges. Event E = both succeed.
from fractions import Fraction as F
from functools import lru_cache
import math,sys
sys.setrecursionlimit(10**6)
def solve(M,a,rho,eps):
    need=(rho+eps)*a
    @lru_cache(None)
    def V(m,j,nu):
        if m==0: return F(0)
        if nu<=rho and j>=need: return F(1)
        if j<need: return F(0)
        b=V(m-1,j-1,nu) if j else F(0)
        if j<m: b=max(b,V(m-1,j,nu))
        n2=nu*(1-F(1,m)); h=F(0)
        if j: h+=F(j,m)*V(m-1,j-1,n2)
        if j<m: h+=F(m-j,m)*V(m-1,j,n2)
        return max(b,h)
    @lru_cache(None)
    def J(s,t):
        (m,j,nu,d1),(m2,j2,nu2,d2)=s,t
        if d1 and d2: return F(1)
        best=F(0)
        for who in (0,1):
            m_,j_,n_,dn=(s,t)[who]
            if dn or m_==0 or j_<need: 
                if not dn: return F(0)
                continue
            def nxt(m3,j3,n3):
                q=(m3,j3,n3,m3>0 and n3<=rho and j3>=need); q=(0,0,F(0),True) if q[3] else q
                return J(q,t) if who==0 else J(s,q)
            if j_: best=max(best,nxt(m_-1,j_-1,n_))
            if j_<m_: best=max(best,nxt(m_-1,j_,n_))
            n2=n_*(1-F(1,m_)); h=F(0)
            if j_: h+=F(j_,m_)*nxt(m_-1,j_-1,n2)
            if j_<m_: h+=F(m_-j_,m_)*nxt(m_-1,j_,n2)
            best=max(best,h)
        return best
    return V,J
res=[];viol=0;prod_bad=0;w=(0,);w2=(0,)
for M in (8,11,13):
  for a in (2,3,4,6,8):
    if a>M: continue
    for rho in (F(1,4),F(1,2),F(2,3)):
      for eps in (F(1,10),F(1,5),F(1,3)):
        if rho+eps>1: continue
        V,J=solve(M,a,rho,eps); p=V(M,a,F(1)); B=math.exp(-2*float(eps)**2*a)
        if p>B: viol+=1; print("VIOL k=1",M,a,rho,eps,float(p),B)
        w=max(w,(float(p)/B,M,a,str(rho),str(eps),float(p),B))
        if M==8 and a<=6:
            s=(M,a,F(1),False); pj=J(s,s); 
            if pj!=p*p: prod_bad+=1
            if pj>B*B: viol+=1; print("VIOL k=2",M,a,rho,eps,float(pj),B*B)
            w2=max(w2,(float(pj)/B**2,M,a,str(rho),str(eps),float(pj),B*B))
print("exact adversary: violations",viol,"| k=1 worst p/bound",w,"| k=2 worst",w2,"| cases where joint optimum != product",prod_bad)
