# Section 2 of short.tex on random finite stars with up to 8 leaves: tests every displayed inequality; the set J is found by trying all sets.
# "min" is the smallest value of (left side - right side); values around -1e-16 are rounding errors.
# Usage: python3 stars.py [seed]
import numpy as np, itertools, sys
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
worst={}
def chk(name,v):
    worst[name]=min(worst.get(name,9e9),v)
cnt=0
for trial in range(6000):
    n=rng.integers(2,9); q=n/ rng.uniform(.3,.97); D=n/q; t=1-D
    pr=rng.choice([.3,.7,.9,1.0]); e=np.triu(rng.random((n,n))<pr,1).astype(float); e=e+e.T
    x=np.array([e[:j,j].sum()/q for j in range(n)])
    c=np.array([rng.random()**rng.choice([.3,1,3])*(1-x[j]) for j in range(n)]); m=1-x-c
    K=1+t/8 if rng.random()<.5 else 1+t*rng.random()*.5
    S=[np.array(b,bool) for b in itertools.product([0,1],repeat=int(n))]
    val=[.5*K*K*(b.sum()/q)**2-c[b].sum()/q for b in S]
    k=int(np.argmax(val)); al=val[k]; J=S[k]
    if al<=1e-9: continue
    cnt+=1; z=J.sum()/q; Q=np.sqrt(2*al)/K; R=np.sqrt(max(D*D-Q*Q,0)); Om=D-(z+Q)/2
    chk("Q<=z",z-Q)
    chk("missing identity",-abs(((1-e).sum()/q**2)-(D*D-2*D+2*(c+m).sum()/q)))
    X=(e[:,J]).sum(1)/q; O=(e[:,~J]).sum(1)/q
    rhs1=np.array([2*c[(e[j]>0)&J].sum()/q for j in range(n)]); rhs2=np.array([2*c[(e[j]>0)&~J].sum()/q for j in range(n)])
    chk("comp1",(rhs1-K*K*np.maximum(X**2-Q*Q,0)).min()); chk("comp2",(rhs2-K*K*((z+O)**2-z*z)).min())
    s=np.sqrt(rhs1+rhs2); om=(D-z-O)+(z-X)/2
    if Om>1e-9: chk("degree",(s-K*R*(1-om/Om)).min())
    W=om[J].sum()/q; mis=1-e
    un=sum((.5 if i==j else 1)*mis[i,j] for i in range(n) for j in range(i,n) if J[i] or J[j])/q**2
    chk("W identity",-abs(W-un)); chk("W<=half missing",.5*mis.sum()/q**2-W)
    chk("x bound",z*D-z*z/2-W-x[J].sum()/q)
    y=min(1,W/(z*Om)) if Om>1e-9 else 0
    chk("cost",z-K*R*z*(1-y)-np.maximum(1-s[J],-9e9).sum()/q)
    nu=z*t+K*K*Q*Q/2-(K*K-1)*z*z/2+y*z*Om
    chk("hits",m[J].sum()/q-nu)
print(cnt,"stars"); [print(f"{k:20s} min {v:.3e}") for k,v in worst.items()]
