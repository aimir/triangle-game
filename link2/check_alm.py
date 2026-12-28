# Test of Lemma 1 of link2.tex: Psi_t = Phi_t + (2 omega q/kappa) m_t never grows when free claims are gamma-greedy
# (random or worst choice among the allowed pairs). Uses only omega*q <= kappa^2/8, as the proof does. Control: claims that ignore the potential.
import random, math, itertools
def game(n,q,ka,ga,mode,rng):
    P=list(itertools.combinations(range(n),2)); N=rng.randint(2,2*n)
    phi=[{f:(rng.random() if rng.random()<.3 else float(rng.random()<.5)) for f in P} for _ in range(N)]
    om=ka*ka/(8*q); D=[0.]*N; c=[0.]*N; op=set(P); worst=-1e9
    pot=lambda f:sum(p[f]*math.exp(om*(D[j]-c[j])) for j,p in enumerate(phi))
    def Psi():
        m=max((pot(f) for f in op),default=0); return sum(math.exp(om*(D[j]-c[j])) for j in range(N))+2*om*q/ka*m
    old=Psi(); start=old
    while len(op)>q+1:
        L=sorted(op); k=rng.randint(1,3); S=rng.sample(L,min(k,len(L))); w=[rng.random() for _ in S]; mu=[(f,x/sum(w)) for f,x in zip(S,w)]
        if rng.random()<.5: mu=[(max(L,key=pot),1.)]           # Maker aims at the largest potential
        op.discard(rng.choice(L)); pr=rng.randint(0,q//2)
        for f in rng.sample(sorted(op),pr):
            op.discard(f)
            for j in range(N): D[j]+=phi[j][f]; c[j]+=phi[j][f]
        g=q-pr
        for j in range(N): D[j]+=(1-ga-2*ka)*g*sum(x*phi[j][f] for f,x in mu)
        for _ in range(g):
            v={f:pot(f) for f in op}; M=max(v.values()); A=[f for f in v if v[f]>=(1-ga)*M]
            f=rng.choice(A) if mode=='random' else min(A,key=v.get) if mode=='worst' else min(v,key=v.get)
            op.discard(f)
            for j in range(N): c[j]+=phi[j][f]
        new=Psi(); worst=max(worst,(new-old)/start); old=new
    return worst
rng=random.Random(5)
for mode in ('random','worst','control'):
    r=[game(rng.randint(6,9),rng.randint(2,5),rng.choice([.125,.1,.05]),rng.choice([0,.2,.5]),mode,rng) for _ in range(60)]
    print(f'{mode:8s} games {len(r)}  largest increase of Psi in one turn, relative to Psi_0: {max(r):.2e}  games with an increase > 1e-12: {sum(x>1e-12 for x in r)}')
