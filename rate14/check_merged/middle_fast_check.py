# Lemma 14 of upper14.tex on abstract boards (only the step (Fast), no threats), with Makers that try to break it. Written by an AI agent.
# th stands for eps_0 q. Claim: if th>=E+3, E=ceil(|A|/b0), then every x has at most th+E+3 plays xk with k played >2th times before.
import numpy as np, sys
rng=np.random.default_rng(int(sys.argv[1])); worst=9e9; non=0; best=[]; vac=0
for trial in range(int(sys.argv[2])):
    n=int(rng.integers(120,400)); th=int(rng.integers(8,16)); m=int(rng.integers(5,60)); b0=int(rng.integers(max(2,m//6),m+2)); mode=trial%3
    O=~np.eye(n,dtype=bool); w=np.zeros(n,int); ex=np.zeros(n,int); X=0; K=np.arange(1,m+1); T=0
    def play(a,b):
        global T
        if not O[a,b]: return False
        if w[b]>2*th: ex[a]+=1
        if w[a]>2*th: ex[b]+=1
        O[a,b]=O[b,a]=False; w[a]+=1; w[b]+=1
        for v in (a,b):
            if w[v]>=th:
                f=np.flatnonzero(O[v]&(w>=th)); f=f[np.argsort(-w[f]+rng.random(len(f)))][:b0]   # Breaker takes the most played ones; any choice is allowed
                if mode==2: f=rng.permutation(np.flatnonzero(O[v]&(w>=th)))[:b0]
                O[v,f]=O[f,v]=False
        return True
    rest=np.arange(m+1,n)
    for k in K:                                  # boost K with fresh partners outside, x stays below th
        for z in rng.permutation(rest):
            if w[k]>2*th+1: break
            if w[z]<th-1: play(int(k),int(z))
    for _ in range(6*th):                        # now x plays into K as long as it can (mode 1: alternating with other plays at x)
        c=[k for k in K if O[0,k] and w[k]>2*th]
        if mode==1 and rng.random()<.3 or not c:
            z=[z for z in rest if O[0,z]]; 
            if not z: break
            play(0,int(z[rng.integers(len(z))]))
        else: play(0,int(c[rng.integers(len(c))]))
    A=int((w>=th).sum()); E=-(-A//b0)
    if th>=E+3: non+=1; worst=min(worst,th+E+3-ex.max()); best.append(ex.max()/(th+E+3))
    else: vac+=1
print('runs with th>=E+3: %d (others: %d); smallest (th+E+3)-(exceptional plays): %d; largest ratio %.2f, median %.2f'%(non,vac,worst,max(best),np.median(best)))
