# Bookkeeping test for Proposition "pair" (part2_v1.tex, Section 5). Written by an AI agent.
# Random triangle-game positions on a small board with random selections, weights pi, times t_x.
# Checks exactly: (p1); sum over threats = c_T(x,k)+c_T(k,x); the first two products = (2/q^2) sum dE c'; constants 2/n and g_T/n.
import numpy as np
rng=np.random.default_rng(3)
def play(n,q,seed):
    rng=np.random.default_rng(seed); beta=q*q/n; eps=.01
    O=~np.eye(n,dtype=bool); N=np.zeros((n,n),bool); E=np.zeros((n,n))
    pi=rng.uniform(0,1,(n,n))*(rng.random((n,n))<.6); np.fill_diagonal(pi,0)
    tx=rng.integers(1,40,n); A=np.exp(2*rng.uniform(.3,3))
    phi=lambda Q: np.minimum(np.exp(2*(1-eps)*Q),A)
    QQ=lambda E: 2/q**2*E@E.T
    # frozen value of the summand for T>=t_x is kept in Phi via 'froz'
    d1=d2=d3=0; T=0; bad=0
    while T<45:
        idx=np.argwhere(np.triu(O,1))
        if len(idx)<3*q: break
        x,k=idx[rng.integers(len(idx))]
        chi=lambda t: pi*(t<tx)[:,None]+(pi*(t<tx)[:,None]).T
        wT=chi(T)*phi(QQ(E))
        thr=[(x,y) for y in range(n) if O[x,y] and N[k,y] and y!=k]+[(k,y) for y in range(n) if O[k,y] and N[x,y] and y!=x]
        ct=lambda a,b: sum(wT[a,y] for y in range(n) if O[a,y] and N[b,y])
        s_thr=sum(wT[a,b] for a,b in thr); d1=max(d1,abs(s_thr-ct(x,k)-ct(k,x)))
        O0=O.copy(); E0=E.copy(); Q0=QQ(E0)
        O[x,k]=O[k,x]=False; N[x,k]=N[k,x]=True
        for a,b in thr: O[a,b]=O[b,a]=False
        f=q-len(thr)
        if f<=0: break
        g=n/(q*f); idx=np.argwhere(np.triu(O,1)); ch=idx[rng.choice(len(idx),min(f,len(idx)),replace=False)]
        sel=rng.random((n,n))<.7   # asymmetric selection: row x may select xk while row k does not
        for a,b in ch:
            O[a,b]=O[b,a]=False
            if sel[a,b]: E[a,b]=beta/2*g
            if sel[b,a]: E[b,a]=beta/2*g
        dE=E-E0; Q1=QQ(E)
        # first two products, unordered open pairs
        P12=2/q**2*(dE@E0.T+E0@dE.T); lhs=np.triu(wT*P12*O0,1).sum()
        cp=np.einsum('xy,yk->xk',wT*O0,E0)
        rhs=2/q**2*(dE*cp).sum(); d2=max(d2,abs(lhs-rhs))
        up=g/n*sum(cp[a,b]+cp[b,a] for a,b in ch); bad+= rhs>up+1e-9
        # (p1)
        act=(T<tx)[:,None]
        dPhi=(pi*act*(O*phi(Q1)-O0*phi(Q0))).sum()
        r=-s_thr+np.triu(chi(T)*(phi(Q1)-phi(Q0))*O0,1).sum()
        d3=max(d3,dPhi-r)
        T+=1
    return d1,d2,d3,bad,T
R=[play(int(rng.integers(20,60)),int(rng.integers(5,12)),s) for s in range(40)]
print('threat identity err %.1e, growth identity err %.1e, (p1) max(lhs-rhs) %.1e (<=0), bound g_T/n violated %d times, turns %d'%(max(r[0] for r in R),max(r[1] for r in R),max(r[2] for r in R),sum(r[3] for r in R),sum(r[4] for r in R)))
