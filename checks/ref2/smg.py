# Exhaustive exact check of the one-step supermartingale inequality of Lemma 'conc' on all states reachable by an
# arbitrary adversary: A={0,1}, v's={0,1}; each vertex also has some outside unclaimed pairs. Freezing included.
# Moves: delete a cross pair / an outside pair (Maker or non-random Breaker claim), or a hedge at any of the 4 vertices.
from fractions import Fraction as F
import itertools,sys
def run(rho,sig,theta,out0):
    V=2;A=2
    def s(nu,i,w): 
        a=min(F(1),rho[i]/nu[i]) if nu[i]>0 else F(1); b=min(F(1),sig[i][w]/nu[V+w]) if nu[V+w]>0 else F(1); return a*b
    def Z(st,i):
        E,out,nu,fr=st
        if fr[i] is not None: return fr[i]
        z=F(1)
        for w in range(A):
            if (i,w) in E: z*=1+s(nu,i,w)*theta
        return z
    def fz(E,out,nu,fr):
        fr=list(fr)
        for i in range(V):
            if fr[i] is None and nu[i]<=rho[i] and all(nu[V+w]<=sig[i][w] for w in range(A)): fr[i]=Z((E,out,nu,tuple([None]*V)),i)
        return (E,out,nu,tuple(fr))
    tot=lambda st: Z(st,0)*Z(st,1)
    full=frozenset(itertools.product(range(V),range(A)))
    st0=fz(full,tuple(out0),(F(1),)*4,(None,)*V); seen={st0};stack=[st0];worst=F(0);n=0
    while stack:
        st=stack.pop(); E,out,nu,fr=st; z=tot(st); succ=[]
        for p in E: succ.append([(F(1),fz(E-{p},out,nu,fr))])
        for x in range(4):
            if out[x]: o=list(out);o[x]-=1; succ.append([(F(1),fz(E,tuple(o),nu,fr))])
            inc=[p for p in E if (p[0]==x if x<V else p[1]==x-V)]; m=len(inc)+out[x]
            if m==0: continue
            nn=list(nu); nn[x]*=1-F(1,m); nn=tuple(nn); L=[(F(1,m),fz(E-{p},out,nn,fr)) for p in inc]
            if out[x]: o=list(out);o[x]-=1; L.append((F(out[x],m),fz(E,tuple(o),nn,fr)))
            succ.append(L)
        for L in succ:
            ex=sum(p*tot(t) for p,t in L); n+=1; worst=max(worst,ex/z)
            for _,t in L:
                if t not in seen: seen.add(t);stack.append(t)
    return len(seen),n,worst
for rho,sig in [((F(1,2),F(2,3)),((F(1,2),F(3,4)),(F(1),F(1,3)))),((F(1),F(1,4)),((F(1,2),F(1,2)),(F(1,4),F(1,2)))),((F(2,5),F(2,5)),((F(3,5),F(1)),(F(3,5),F(2,5))))]:
    for th in (F(1,5),F(3)):
        print(rho,sig,'theta',th,'states,transitions,max E[Z\']/Z =',*run(rho,sig,th,(1,1,1,1)))
