# Sanity check of the mixture lemma: Psi_t <= Psi_{t-1} on random small instances (not part of the proof).
# K_v, N random weight functions on the pairs, random prescribed claims, random or greedy-adversarial mu.  Output: largest Psi_t/Psi_{t-1}, largest D-c, bound.
import numpy as np, math
rng=np.random.default_rng(5); worst=0; wd=0
for trial in range(300):
    v=int(rng.integers(6,16)); P=v*(v-1)//2; N=int(rng.integers(1,40)); ka=float(rng.choice([1/8,1/20])); q=int(rng.integers(1,7)); om=ka*ka/(8*q)
    phi=rng.random((N,P))*(rng.random((N,P))<rng.choice([.2,.7])); phi=np.round(phi) if rng.random()<.5 else phi
    op=np.ones(P,bool); D=np.zeros(N); c=np.zeros(N); pot=np.exp(om*(D-c)); m=max(pot@phi); Psi=pot.sum()+2*om*q/ka*m
    while op.sum()>q+1:
        pre=op.copy(); f=pot@phi; o=np.flatnonzero(op)
        mode=rng.integers(3)
        if mode==0: mu=np.zeros(P); mu[o[np.argmax(f[o])]]=1
        elif mode==1: mu=np.zeros(P); mu[rng.choice(o)]=1
        else: mu=np.zeros(P); mu[o]=rng.dirichlet(np.full(len(o),.2))
        e=o[np.argmax(mu[o])]; op[e]=False; g=int(rng.integers(0,q+1))
        for x in rng.permutation(np.flatnonzero(op))[:q-g]: op[x]=False; D+=phi[:,x]; c+=phi[:,x]
        D+=(1-2*ka)*g*(phi@mu); pot=np.exp(om*(D-c))
        for _ in range(g):
            o=np.flatnonzero(op); f=pot@phi; x=o[np.argmax(f[o])]; op[x]=False; c+=phi[:,x]; pot=np.exp(om*(D-c))
        o=np.flatnonzero(op); m=max((pot@phi)[o]) if len(o) else 0; new=pot.sum()+2*om*q/ka*m
        worst=max(worst,new/Psi); Psi=new; wd=max(wd,(D-c).max()/(math.log(2*N)/om))
print("300 random games: largest Psi_t/Psi_(t-1) = %.12f (must be <= 1), largest (D-c)/bound = %.4f (must be <= 1)"%(worst,wd))
