"""Same requirements, but with constants a_i * kappa^{k_i}: this shows the exponent c=1/k_0 as kappa->0.
Literal: every table error <= mu^4 (as in the text).  Refined: the uniform C/R errors are compared with mu
and only the averaged errors go through the Markov step (threshold mu^3 and mu^2)."""
from constants import *
import sys
def run(ex,uniform):
    e1,e2,e3,e4,e5,e0=ex; a=[]
    G=[['C mu/eta<=sigma/2','mu(1+sigma)<=sigma/2','C mu<=delta/8','2mu<delta rho/160','mu+2/q<delta/8','2mu^2+mu^3<=mu/2'],
       ['T3 errors<=mu^4','T4 errors<=mu^4','d_y<=mu^2 avg','T3 uniform part<=mu/2','T4 uniform part<=mu/4... ','C mu/eta<=sigma/2','C mu<=delta/8'],
       ['T3 errors<=mu^4','T4 errors<=mu^4','T3 average part<=mu^3/64','T4 average part<=mu^2/32','avg(c): eps+6nu<=1/R'],
       ['# classes<=M','C1<=M'],
       ['T3 errors<=mu^4','T4 errors<=mu^4','T3 average part<=mu^3/64','T4 average part<=mu^2/32','fast: E+3<=theta q/2','Cnu<=eps'],None]
    def par(l,k):
        l=l+[l[j] if False else None for j in range(len(l),6)]
        big=mpf(10)**400
        v=lambda j,e,s: mpf(10)**l[j]*k**(s*e) if l[j] is not None else None
        mu=v(0,e1,1); iR=v(1,e2,1); eps=v(2,e3,1)
        if iR is None: iR=mu*mpf(10)**-60*k**20
        if eps is None: eps=iR*mpf(10)**-200*k**100
        lnM=v(3,e4,-1); lnM=lnM if lnM is not None else 1/eps**3
        l5=v(4,e5,-1); l5=l5 if l5 is not None else lnM*1000
        ln=v(5,e0,-1); ln=ln if ln is not None else l5*mpf(10)**9
        return dict(k=k,mu=mu,R=ceil(1/iR),eps=eps,lnM=lnM,lnnu=-l5,lnxi=-l5,lnn=ln)
    l=[]
    for i in range(6):
        sgn=-1 if i<3 else 1
        for m in range(0,2400):
            x=sgn*mpf(m)/4
            if all(s>=0 for k in grid for n,s in reqs(**par(l+[x],k),uniform=uniform) if G[i] is None or n in G[i]): break
        else: return None,(i,l)
        l.append(x)
    return l,None
for name,ex,u in [('literal',(2,9,47,113,113,113),False),('refined',(2,3,21,49,49,49),True)]:
    print(name,ex,'log10 of the factors a_i:',[float(x) if x is not None else None for x in (run(ex,u)[0] or [None])],flush=True)
    import constants
    l=run(ex,u)[0]; g0=grid[:]
    grid.extend([mpf(10)**-j for j in (30,60,100,200,400)])     # the same factors must also work far below the first grid
    print('   factors on the grid down to 1e-400:',[float(x) for x in run(ex,u)[0]],flush=True)
    grid[:]=g0
    for i,step in ((0,-1),(1,-1),(2,-1),(3,-1),(5,-1)):          # smaller exponent: fails far below for any factor <= 10^1000
        e=list(ex); e[i]+=step
        grid.extend([mpf(10)**-j for j in (2000,20000)]); r=run(e,u)[0]; grid[:]=g0
        print('   exponent no. %d lowered by 1: %s'%(i+1 if i<5 else 0,'still possible' if r else 'impossible'),flush=True)
