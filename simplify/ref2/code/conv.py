# (1) Fact 1: signed defect f-((1-x)^2-Delta) must be <= O(1/N)
# (2) (B:QM): Q = M_xy([0,c]) + M_yx([0,c']) from the logs, M computed from its definition with clocks
# (3) the marked row as a star: level reaches 1-zeta, not more
import numpy as np, limit_system as L
L.LEN=1.6
for N in(16,32,64):
    R=L.run(1,N=N,dm=.1 if N>40 else .05,mode='burst'); b=L.check(R,1,200)
    print('N',N,'pair lemma max',round(b[0],4),'Fact1 max signed defect',round(b[1],4),'min(1-lam)-zeta',round(b[2],3),'marked level',round(R['lam'][-1],3))
    # QM with clocks
    N=R['N'];P=R['plays'];M=N+1;w=R['w'];err=0;rng=np.random.default_rng(0)
    A=np.array([p[:6] for p in P]); 
    # directed plays: u,v,mass,clock u,clock v
    d=np.vstack([A[:,:5],A[:,[1,0,2,4,3]]])
    tab=[[None]*M for _ in range(M)]
    for u in range(M):
        du=d[d[:,0]==u]
        for v in range(M): tab[u][v]=du[du[:,1]==v][:,2:]          # mass, clock of u, clock of v
    ends=R['hist']
    for _ in range(20):
        j=int(rng.integers(len(ends)//4,len(ends))); x=int(rng.integers(M)); y=int(rng.integers(N))
        if x==y: continue
        cx,cy=ends[j][0][x]-1e-12,ends[j][0][y]-1e-12
        def Mxy(x,y,c):
            s=0
            for z in range(N):
                if z in(x,y): continue
                T=tab[x][z]; T=T[T[:,1]<c]; U=tab[z][y]
                for m,_,cz in T: s+=m*U[U[:,1]<cz,0].sum()+0
            return s/N
        def Dc(x,z,c): T=tab[x][z]; return T[T[:,1]<c,0].sum()
        Q=sum(Dc(x,z,cx)*Dc(y,z,cy) for z in range(N) if z not in(x,y))/N
        q=Mxy(x,y,cx)+Mxy(y,x,cy); err=max(err,abs(Q-q)); 
    print('     QM: last Q=%.4f, sum of the two M=%.4f, max error %.1e'%(Q,q,err),flush=True)
# star at the marked row on a fresh board
beta=2.2; lam=0; N=2000; H=np.ones(N); k=0
for k in range(N):
    d=H[k]/(beta*(1-lam)) ; lam+=d/N        # star: S=lam, all of the kind k is closed
    if lam>=1: break
print('star: final level %.4f, 1-zeta=%.4f'%(lam,1-np.sqrt(1-2/beta)))
