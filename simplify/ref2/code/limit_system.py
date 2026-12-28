# Discretised limit system: N kinds of mass 1/N (typical rows) and one marked row of mass 0.
# Play (a,b) of mass dm: D_ab += dm, free closing beta*(1-S)*dm at ab, hits H_aj *= exp(-beta*dm/N*D_bj).
# Logs all plays with both clocks and then recomputes the statements of the section
# "The limit consists of rows" from the logs, by their definitions with clocks.
import numpy as np, sys
LEN=1.0
def h(x): return .5*x*(1-x)
def run(seed,N=24,beta=2.2,dm=.05,mode='random',burst=0.3):
    r=np.random.default_rng(seed); z2=1-2/beta
    M=N+1; m=N                                   # index N = marked row
    w=np.ones(M)/N; w[m]=0                       # masses
    D=np.zeros((M,M)); H=np.ones((M,M)); np.fill_diagonal(H,0)
    clock=np.zeros(M); time=0.; plays=[]; hist=[]; Dl=np.zeros(M); worst=(9,None); worstm=9
    closed=lambda: 1-H@w-w*0
    def S(): 
        X=(D*w)@H.T; return X+X.T
    def play(a,b,d):
        nonlocal time
        s=float((D[a]*w)@H[b]+(D[b]*w)@H[a])
        d=min(d,H[a,b]/(beta*max(1-s,1e-9)))
        if d<1e-6: return False
        plays.append((a,b,d,clock[a],clock[b],time,s,float((D[a]*w)@H[b]),float((D[b]*w)@H[a]),float(D[a]@w),float(D[b]@w)))
        for u,v in((a,b),(b,a)):
            if u!=m: pass
            f=np.exp(-beta*d*w[v if v!=m else 0]*D[v]) if v!=m else np.ones(M)
            f[u]=1; f[v]=1
            H[u]*=f; H[:,u]*=f                    # hits of the row u through partner v
        H[a,b]-=beta*(1-s)*d; H[b,a]=H[a,b]=max(H[a,b],0)
        D[a,b]+=d; D[b,a]+=d
        time+= 0 if m in(a,b) else d/N**2
        clock[:]=time+D@w+1-np.where(np.arange(M)==m,(H@w),(H@w)+w)
        return True
    steps=int(LEN*N*N*.5/dm)
    msteps=0; jumpkind=None
    for t in range(steps):
        lam=D@w
        if mode=='greedy' and r.random()<.7:
            Z=S()+np.maximum.outer(h(lam),h(lam)); Z[H<=1e-3]=0
            a=m if r.random()<.5 else int(np.unravel_index(Z[:m,:m].argmax(),(m,m))[0])
            b=int((Z[a]+.05*r.random(M)).argmax())
        else:
            a=int(r.integers(N)); b=int(r.integers(N))
        if mode=='burst' and r.random()<.02:      # one kind (or the marked row) is played out at once: a "jump"
            a=int(r.integers(M)); 
            for k in r.permutation(N)[:int(N*.8)]:
                if k!=a and lam[a]<.7: play(a,int(k),min(H[a,k]/beta,1.0)*r.random())
                lam=D@w
            continue
        if mode=='random' and r.random()<.08: a=m
        if a!=b and H[a,b]>0: play(a,b,dm)
        if t%7==0:
            lam=D@w; s=S(); op=H>1e-3; np.fill_diagonal(op,False)
            g=1-s-np.maximum.outer(h(lam),h(lam)); g[~op]=9
            worst=min(worst,(float(g[:m,:m].min()),t)); worstm=min(worstm,float(g[m,:m].min()))
        hist.append((clock.copy(),D.copy(),H.copy(),time))
    return dict(N=N,beta=beta,w=w,plays=plays,hist=hist,D=D,H=H,worst=worst,worstm=worstm,lam=D@w)
def check(R,seed=0,trials=400):
    r=np.random.default_rng(seed); N,beta,w=R['N'],R['beta'],R['w']; M=N+1; hist=R['hist']; P=R['plays']
    z2=1-2/beta; bad=-9; area=-9; r2=0; qm=0
    # pair lemma for clocks taken at two different times t2<=t1
    for _ in range(trials):
        i,j=sorted(r.integers(len(hist),size=2)); x=int(r.integers(M)); y=int(r.integers(N))
        if x==y: continue
        Hx=hist[j][2][x,y]; Q=float((hist[j][1][x]*w)@hist[i][1][y])
        if Hx>0: bad=max(bad,np.log(Hx)+beta*Q)
    # Fact 1 with the point o: <f><=(1-x)^2-Delta (signed defect; hits by plays at the other endpoint make it negative)
    Del=np.zeros(M); fin=np.zeros(M)
    for (a,b,d,ca,cb,t,s,A,C,la,lb) in P:
        if b!=N: Del[a]+=2*d*w[b]*(la-A)
        if a!=N: Del[b]+=2*d*w[a]*(lb-C)
    f=2/beta*(R['H']@w)+z2; lam=R['lam']; self_=np.where(np.arange(M)==N,0,2/beta/N)
    return bad,np.max(f+self_-((1-lam)**2-Del)),float((1-lam).min()-np.sqrt(z2)),Del.max()
if __name__=='__main__':
    for mode in('random','burst','greedy'):
        for seed in range(3):
            R=run(seed,mode=mode); b=check(R,seed)
            print(mode,seed,'max log H+beta Q=%.4f'%b[0],'| Fact1 max signed defect %.3f'%b[1],'| min(1-lam)-zeta=%.3f'%b[2],'Delta max %.3f'%b[3],'| min 1-S-max h: typ %.4f marked %.4f'%(R['worst'][0],R['worstm']),'lam* %.2f'%R['lam'][-1],flush=True)
