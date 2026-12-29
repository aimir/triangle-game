# One or many rounds of Lemma "round"/"many" on a real board (all touched vertices are explicit; claims to untouched
# vertices are only counted at the touched end, Breaker has as many of them as he likes).
# Every inequality of the accounting is asserted with the ACTUAL numbers (k, M, clean threshold) in place of zeta.
import numpy as np, sys
class Board:
    def __init__(s,q,cap,A,seed=0):
        s.q=q; s.C=np.zeros((cap,cap),bool); s.c=np.zeros(cap); s.d=np.zeros(cap,int); s.n=0; s.nb={}; s.A=A
        s.ex=np.zeros(cap); s.cnt_ex=0; s.rng=np.random.default_rng(seed); s.turns=0; s.log=[]
    def new(s,m):
        v=np.arange(s.n,s.n+m); s.n+=m; assert s.n<=len(s.c); 
        for i in v: s.nb[int(i)]=[]
        return v
    def z(s,v): return s.d[v]-s.c[v]/s.q
    def maker(s,u,v):
        assert not s.C[u,v] and v not in s.nb[u]
        s.d[u]+=1; s.d[v]+=1; s.nb[u].append(v); s.nb[v].append(u); s.turns+=1; s.left=s.q; s.play=(u,v)
        for a,b in ((u,v),(v,u)):                       # threats
            for t in s.nb[a]:
                if t!=b and not s.C[t,b]: s.claim(b,np.array([t]))
    def free(s,u,o):                                    # those of o for which u-o is open
        o=o[(~s.C[u,o])&(o!=u)]; m=s.nb[u]
        return o[~np.isin(o,m)] if m else o
    def claim(s,u,o):
        o=s.free(u,np.asarray(o))[:max(0,int(s.left))]; m=len(o)
        if m==0: return 0
        s.C[u,o]=True; s.C[o,u]=True; s.c[u]+=m; s.c[o]+=1; s.left-=m
        x=s.isextra(u,o); s.ex[u]+=x.sum(); s.ex[o]+=x; s.cnt_ex+=int(x.sum()); return m
    def outside(s,u,m):                                 # m claims from u to untouched vertices
        m=min(int(m),s.left); 
        if m<=0: return
        s.c[u]+=m; s.left-=m
        if s.outextra(u): s.ex[u]+=m; s.cnt_ex+=m
    def isextra(s,u,o):
        if s.mode=="hub":
            if u==s.x: return np.zeros(len(o),bool)
            return (o!=s.x)&~((s.isleaf[u])&(s.isleaf[o]))
        y,w=s.play
        return np.zeros(len(o),bool) if u in(y,w) else (o!=y)&(o!=w)
    def outextra(s,u): return u!=s.x if s.mode=="hub" else u not in s.play
def hubphase(B,k,br,W):
    B.mode="hub"; x=int(B.new(1)[0]); B.x=x; B.isleaf=np.zeros(len(B.c),bool); Y=B.new(k); e0=B.cnt_ex
    for i,y in enumerate(Y):
        y=int(y); B.isleaf[y]=True; B.maker(x,y); br.hub(B,x,Y[:i+1],W); B.outside(x,B.left)
        E=B.cnt_ex-e0; psi=B.q*B.z(x)-(i+1)**2/2
        assert psi>=E-(i+1)/2-1e-6
        if psi>=B.A*B.q:
            assert E<=(B.A+1.5)*B.q; return x,Y[:i+1],True
    assert B.cnt_ex-e0<=(B.A+.5)*B.q
    return x,Y,False
def rnd(B,Ws,ell,b,k,M,kap,br,verbose=False):
    q=B.q; g=len(Ws); B.ex[:]=0; B.cnt_ex=0
    x,Y,win=hubphase(B,k,br,Ws)
    if win: return "HUB",None,len(Y),None
    used=np.zeros(len(B.c),bool); U={}; sumE=0; beta=0; types=[0]*(g+1); hubex=B.cnt_ex
    size=[len(w)/q for w in Ws]
    def clean(S): return S[(~used[S])&(B.ex[S]<=kap*q)]
    B.mode="cycle"; loss1=kap+(k+2*g*M)/q
    def E(v): 
        i=U[v]; return B.z(v)-(ell[i]+size[i+1]/(4*g) if i<g-1 else b)
    for _ in range(M):
        Yc=clean(Y)
        if len(Yc)==0: return "NOCLEAN",None,0,None
        y=int(Yc[np.argmax(B.z(Yc))]); c0=B.c[y]; ws=[]; s0=0; b0=B.cnt_ex; mE=0
        assert c0<=loss1*q+1e-6
        for i in range(g):
            cand=clean(Ws[i]); used[y]=True
            assert (B.z(cand)>=ell[i]-loss1-1e-9).all()
            o=B.free(y,cand)
            if len(o)==0: break
            w=int(o[np.argmax(B.z(o))]); ws.append(w); used[w]=True
            e1=B.cnt_ex; B.maker(y,w); br.cyc(B,x,y,w,i,Ws,Y,used,U,ell,b); 
            U[w]=i; s0+=B.z(w)-ell[i]; mE+=E(w)
        j=len(ws); types[j]+=1; bt=(B.cnt_ex-b0)/q; beta+=bt
        if j==0: return "TYPE0",None,0,None
        if j<g:
            nc=len(Ws[j])-len(clean(Ws[j])); assert B.c[y]>=len(Ws[j])-nc
            assert s0>=(len(Ws[j])-nc)/q-(j+1)*loss1+bt-1e-6,(s0,bt)
        else:
            U[y]=g-1; mE+=E(y); 
            assert B.z(y)+s0>=g+1-(g+1)*loss1+bt-1e-6
        sumE+=mE
    end=sum(E(v) for v in U); tot=len(U)*4*g*M/q+beta
    assert end>=sumE-tot-1e-6,(end,sumE,tot)
    good=[v for v in U if E(v)>=0]; cl=[[v for v in good if U[v]==i] for i in range(g)]
    return "OK",cl,k+sum(t*i for i,t in enumerate(types)),dict(types=types,sumE=end/len(U),beta=beta,hubex=hubex/q,hubpsi=(B.q*B.z(x)-k*k/2)/q)
# ---------------- Breakers
class Breaker:
    pre=0.0
    def __init__(s,kind,pre=0.0,lam=6.0): s.kind=kind; s.pre=pre; s.lam=lam
    def hub(s,B,x,Y,W):                                 # spends up to pre*A*q extra claims: closes the new leaf to the old sets, top set first
        y=int(Y[-1]); lim=s.pre*B.A*B.q if s.pre<9 else 1e18
        if s.pre==0: return
        for S in reversed(W):
            m=min(lim-B.cnt_ex,B.left)
            if m<=0: break
            B.claim(y,S[np.argsort(-B.z(S))][:int(m)])
    def cyc(s,B,x,y,w,i,Ws,Y,used,U,ell,b):
        g=len(Ws); nxt=Ws[i+1] if i+1<g else None; K=s.kind
        if K=="rand": K=B.rng.choice(["close","split","greedy","atw","closeall"])
        touched=np.concatenate(Ws+[Y]) 
        if K in("close","closeall","closelast") and nxt is not None and (K!="closelast" or i==g-2):
            o=B.free(y,nxt); o=o[(~used[o])&(B.ex[o]<=.2*B.q)]
            if K=="closeall": o=touched
            B.claim(y,o)
        if K=="greedy":
            ch=max(1,B.q//20); base=max(ell)
            while B.left>0:
                e=np.exp(s.lam*(B.z(touched)-base)); best=None
                ev=dict(zip(touched.tolist(),e.tolist()))
                L=[y,w]+[int(t) for t in touched[np.argsort(-e)[:4]]]
                for u in dict.fromkeys(L):
                    f=(~B.C[u,touched])&(touched!=u); 
                    if B.nb[u]: f&=~np.isin(touched,B.nb[u])
                    ee=np.where(f,e,0); m=min(ch,B.left)
                    t=np.argpartition(-ee,m)[:m] if m<len(ee) else np.arange(len(ee))
                    # last hope of y: closing it to the next set is worth something extra
                    v=m*ev[u]+ee[t].sum()
                    if best is None or v>best[0]: best=(v,u,touched[t[ee[t]>0]],m)
                _,u,t,m=best; r=B.claim(u,t); B.outside(u,m-r)
            return
        if K=="olds" and U:                               # lowers the best old vertices of U with half of his claims
            for u in sorted(U,key=lambda v:-B.z(v))[:5]: B.outside(u,min(B.left,B.q//10))
        if K in("split","olds","closelast"):              # equal leads at y and w
            zy,zw=B.z(y),B.z(w); r=B.left/B.q; a=min(max((zy-zw+r)/2,0),r); m=int(a*B.q)
            o=B.free(y,touched); B.outside(y,m-B.claim(y,o[np.argsort(-B.z(o))][:m]) if m>0 else 0)
        r=B.left                                            # everything else at w, against the best old vertices
        o=B.free(w,touched); o=o[np.argsort(-B.z(o))][:r]; B.claim(w,o); B.outside(w,B.left)
