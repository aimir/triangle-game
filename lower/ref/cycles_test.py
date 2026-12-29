# Test of the lemma on one round (lower2.tex, "One round"): leaves y are played against W_1, then W_2, ..., W_g.
# Vertices touched by Maker are explicit; Breaker's claims to other vertices are only counted. Lead z = d - c/q.
# Part 1: accounting with random Breakers. Part 2: raising a set from level 2 to about 2.45 with g=2 and few turns.
import numpy as np, sys
rng=np.random.default_rng(1)
class Board:
    def __init__(s,q,N): s.q=q; s.c=np.zeros(N); s.d=np.zeros(N,int); s.n=0; s.turns=0
    def new(s,m,z=None,d=0):
        v=np.arange(s.n,s.n+m); s.n+=m
        if z is not None: s.d[v]=d; s.c[v]=s.q*(d-z)
        return v
    def z(s,v): return s.d[v]-s.c[v]/s.q
def one_round(b,W,k,M,policy,A=5,extra=0.0,zeta=0.02):
    """returns list of cycles (type, [w's], y, beta) ; policy(b,i,y,w,openW) -> (set of pairs to close at y, free claims at y)"""
    q=b.q; g=len(W); Y=b.new(k); b.d[Y]=1; b.c[Y]+=k-1; b.turns+=k
    e=np.zeros(len(b.c)); pre={}                                 # extras per vertex since the start of the round, pre-closed pairs
    ex=int(rng.random()*(A+1)*q)                                 # extras of the hub phase: close leaves to W_1, as many as possible
    for y in Y:
        if ex<len(W[0]): break
        pre[y]=set(W[0].tolist()); b.c[y]+=len(W[0]); e[y]+=len(W[0]); b.c[W[0]]+=1; e[W[0]]+=1; ex-=len(W[0])
    used=np.zeros(len(b.c),bool); out=[]; done=[]; W=[S[np.argsort(-b.z(S))] for S in W]; cur=0
    for _ in range(M):
        while cur<len(Y) and e[Y[cur]]>min(zeta*q,len(W[0])/10): cur+=1
        if cur>=len(Y): break
        y=int(Y[cur]); cur+=1; used[y]=True; closed=set(pre.get(y,())); ws=[]; beta=0.; c0=b.c[y]; raise_=0.
        for i in range(g):
            w=next((int(v) for v in W[i] if not used[v] and e[v]<=zeta*q and int(v) not in closed),None)
            if w is None: break
            used[w]=True; ws.append(w); b.turns+=1; b.d[y]+=1; b.d[w]+=1
            tgt,py=policy(b,i,y,w,[S[~used[S]] if len(closed)==0 else np.array([v for v in S[~used[S]].tolist() if v not in closed],int) for S in W])
            be=int(extra*rng.random()*q); tgt=tgt[:q]; closed|=set(tgt.tolist()); b.c[tgt]+=1
            p=min(q,len(tgt)+py); be=min(be,q-p); b.c[y]+=p; b.c[w]+=q-p-be; beta+=be; raise_+=(p+be)/q
            # extras: half of them lower earlier outputs, the other half goes to vertices outside
            if be and done:
                hit=rng.choice(done,size=min(len(done),5),replace=False); b.c[hit]+=be/2/len(hit)
        assert abs(raise_-(b.c[y]-c0+beta)/q)<1e-9               # sum of the raises of the w's = (new claims at y + extras)/q
        out.append((len(ws),ws,y,beta)); done+=ws+([y] if len(ws)==g else [])
    return out
# ---------- Part 1
def pol_random(b,i,y,w,op):
    r=rng.random(); q=b.q
    if r<.35 and i+1<len(op): return op[i+1],0
    if r<.5: return np.concatenate(op[i+1:]) if i+1<len(op) else np.zeros(0,int),0
    if r<.6: return np.zeros(0,int),int(rng.random()*q)
    return np.zeros(0,int),0
bad=0; mn=9
for trial in range(60):
    q=20000; g=int(rng.integers(1,5)); a=g-1+rng.random()*.99; bb=a+.25; b=Board(q,22000)
    sz=np.sort(rng.integers(1500,4000,size=g)); lv=[a+rng.random()*.2 for _ in range(g-1)]+[a]
    W=[b.new(int(s),l,int(a)+2) for s,l in zip(sz,lv)]
    base={}
    for S,l in zip(W[:-1],lv): base.update({int(v):l for v in S})
    base.update({int(v):bb for v in W[-1]})
    T=[len(W[l+1])/(4*g*q) for l in range(g-1)]+[0.]
    cyc=one_round(b,W,2500,30,pol_random,extra=rng.choice([0,.3,1]),zeta=.006)
    tot=0; need=0; U=[]
    for t,ws,y,be in cyc:
        for l,w in enumerate(ws): tot+=b.z(w)-base[int(w)]-T[l]; U.append((b.z(w)-base[int(w)],T[l]))
        if t==g: tot+=b.z(y)-bb; U.append((b.z(y)-bb,0.))
        need+=len(W[t])/(4*q) if t<g else 1/8
    good=sum(1 for e,t in U if e>=t); mn=min(mn,(tot-need)/len(cyc)); bad+= tot<need or good==0
print("part 1: 60 random positions, g=1..4: raise identity exact in every cycle; positions without a raised vertex or with a too small sum:",bad,
      "; least (sum - need)/cycle %.3f"%mn)
# ---------- Part 2
def run(q,m,s,rounds,mode,extra):
    why='all rounds'; b=Board(q,60000); Q=b.new(m,2.0,3); W1=b.new(s,2.0,3); t0=b.turns; best=[]
    def pol(b,i,y,w,op):
        if i==1: # last play y w with y of degree 3 now: split evenly
            f=max(0,min(q,(q+(b.z(y)-b.z(w))*q)/2)); return np.zeros(0,int),int(f)
        if mode=="close": return op[1],0
        if mode=="open": return np.zeros(0,int),0
        cost=len(op[1])/q                                          # adaptive: close while w stays below 2.4
        return (op[1],0) if b.z(w)-1+1+cost-1<=2.4 else (np.zeros(0,int),0)
    for r in range(rounds):
        k=int(5*q/len(W1))+len(W1)+20
        cyc=one_round(b,[W1,Q],k,len(W1),pol,A=2,extra=extra)
        allv=np.arange(b.n); mx=np.sort(b.z(allv))[::-1]
        keep=np.array([w for t,ws,y,be in cyc for w in ws[:1]]); 
        if len(keep)<3: why='no cycle'; break
        keep=keep[np.argsort(-b.z(keep))]; W1=keep[:max(3,int(len(keep)*.9))]
        best.append((round(float(np.mean(b.z(W1))),3),round(float(mx[:20].mean()),3)))
        if mx[4]>=2.44: why='level reached'; break
    return best,b.turns/q,len(W1),why
for mode in ("close","open","adaptive"):
    for extra in (0,.05):
        be,t,s,why=run(100000,5000,1000,14,mode,extra)
        print("part 2: Breaker %-8s extras %.2f: after %2d rounds, %.2f q turns: mean lead of W_1 %.2f, mean of the 20 largest leads %.2f, |W_1|=%d (%s)"%(mode,extra,len(be),t,be[-1][0],be[-1][1],s,why),flush=True)
