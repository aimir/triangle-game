# exact bookkeeping of corner.tex in real games: eq (turn), Lemma count(b) (without the calibration step), the accounting of Ans in Section 7,
# Lemma load (b),(c) for the three-round service with small ell, Theta
import random
def game(seed,n,q,other,maker,ell,Theta,Gam):
    R=random.Random(seed); N=[set() for _ in range(n)]; O=[set(range(n))-{x} for x in range(n)]
    P=[set() for _ in range(n)]; W=[0]*n; F=[set() for _ in range(n)]; Ans=[set() for _ in range(n)]; Cp=[set() for _ in range(n)]
    log=[]; sf=[0]*n; serv=[[] for _ in range(n)]; err=[]
    def close(x,y,kind):
        O[x].discard(y);O[y].discard(x);P[x].add(y);P[y].add(x)
        if kind!='o': Cp[x].add(y);Cp[y].add(x)
    t=0
    while any(O):
        op=[(x,y) for x in range(n) for y in O[x] if x<y]
        if maker=='r': a,k=R.choice(op)
        elif maker=='s':
            c=[p for p in op if 0 in p]; a,k=R.choice(c or op)
        else: a,k=max(op,key=lambda p:(len(N[p[0]])+len(N[p[1]]),R.random()))
        NTa,NTk=set(N[a]),set(N[k]); Oa,Ok=set(O[a]),set(O[k])
        A1=NTk&Oa; A2=NTa&Ok; f=q-len(A1)-len(A2)
        if f<1 or len(op)<=f+len(A1)+len(A2)+other+1: break
        for x,Nx,Nk,Ox,Oy in ((a,NTa,NTk,Oa,Ok),(k,NTk,NTa,Ok,Oa)):
            waste=len(Nx-Oy); W[x]+=waste
            if f+len(Nk&Ox)!=q-len(Nx)+waste: err.append('turn')
        close(a,k,'p')
        for y in A1: close(a,y,'t'); Ans[a].add(y)
        for y in A2: close(k,y,'t'); Ans[k].add(y)
        N[a].add(k);N[k].add(a); log.append((a,k,f,A1,A2)); sf[a]+=f; sf[k]+=f
        op=[(x,y) for x in range(n) for y in O[x] if x<y]
        for (x,y) in R.sample(op,f): close(x,y,'f'); F[x].add(y);F[y].add(x)
        op=[(x,y) for x in range(n) for y in O[x] if x<y]
        for (x,y) in R.sample(op,other): close(x,y,'o')
        # loads
        Ou=[O[x]|P[x] for x in range(n)]; Pst=None
        sv=[x for x in sorted(range(n),key=lambda x:-len(P[x]))[:Gam] if len(P[x])>=ell]
        late=[]
        start={x:set(P[x]) for x in sv}
        for x in sv:
            S=start[x]; serv[x].append(set(S)); uni=set(S)
            for rd in range(3):
                U={z for z in O[x] if len(N[z]&S)>=Theta}
                for z in U: O[x].discard(z);O[z].discard(x); late.append((z,x))
                S=U
                if rd<2: uni|=S
            P[x]=set(S)
            for z in O[x]:
                if len(N[z]&uni)>3*Theta: err.append('loadb')
        for z,x in late: P[z].add(x)
        for x in range(n):
            if x not in sv and (O[x]|P[x])!=Ou[x]: err.append('unserved')
            if x in sv and any(len(N[z]&(Ou[x]-(O[x]|P[x])))>3*Theta for z in O[x]): err.append('served')
        t+=1
    for x in range(n):
        m=len(N[x])
        if sf[x]+len(Ans[x])!=m*q-m*(m-1)//2+W[x]: err.append('countb')
        if Ans[x]&F[x]: err.append('disj')
        tot=set()
        for S in serv[x]:
            if S&tot: err.append('servdisj')
            tot|=S
    # accounting of Ans in Section 7 for all open pairs
    c=0
    for a in range(n):
        for b in O[a]:
            c+=1; H=0; rhs=0
            for (u,v,f,A1,A2) in log:
                if a not in (u,v): continue
                k,An=(v,A1) if u==a else (u,A2)
                if k in O[b]: H+=len(An&Cp[b])
                else: rhs+=q-f
            if len(Ans[a]&Cp[b])>rhs+H: err.append('ans')
    return t,sum(len(s) for s in serv),c,sorted(set(err))
for mk in 'rsg':
    for (n,q) in ((40,10),(60,12)):
        for s in range(3): print(mk,n,q,'turns, services, open pairs, violations:',game(s,n,q,2,mk,4,2,8))
