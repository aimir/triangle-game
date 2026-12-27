# Explicit fluid schedule ("relabel attack") against the level-typed, need-weighted rule. Types:
# F rest, A0,A1 (mass a), I0,I1 (mass p), K0,K1 auxiliary centres (mass kap).  See NOTES.md for the idea.
# Rule: after a play (i,j) the threats are closed; the free claims are put at the needier end (logistic, LAM); at i the other end is j' with
# |level(j')-level(j)|<DEL, chosen ~ m W exp(LAM*need) (rule 'uniform': ~ m W); if nobody of that level is open, anybody is allowed.
import numpy as np, sys
beta=float(sys.argv[1]); a=float(sys.argv[2]); p=float(sys.argv[3]); LAM=float(sys.argv[4]); DEL=float(sys.argv[5]); X=float(sys.argv[6]); rule=sys.argv[7] if len(sys.argv)>7 else 'level'
kap=float(sys.argv[8]) if len(sys.argv)>8 else .01
cr=float(sys.argv[11]) if len(sys.argv)>11 else 0. # mass of each crowd D1, D0: raised on F together with I1, I0, so that claims at the hosts are spread over them
names=['F','A0','A1','I0','I1','K0','K1','D0','D1']; F,A0,A1,I0,I1,K0,K1,D0,D1=range(9)
m=np.array([1-2*a-2*p-2*kap-2*cr,a,a,p,p,kap,kap,cr,cr]); n=9
W=np.ones((n,n)); d=np.zeros((n,n)); need=np.zeros(n)
lev=lambda: d@m
T=lambda i,j: float((m*d[i]*W[:,j]).sum())
S=lambda i,j: T(i,j)+T(j,i)
QS=float(sys.argv[10]) if len(sys.argv)>10 else .4
def play(pairs,dt):
    """pairs: list of (i,j,rate) ; rate = level per unit time at the end i"""
    global W,d,need
    g=np.zeros((n,n)); gn=np.zeros(n); x=lev(); dd=[]
    def add(A,B,v):
        g[A,B]-=v
        if A!=B: g[B,A]-=v
    for i,j,r in pairs:
        if W[i,j]<1e-3: return False
        r=r/m[j]; s=S(i,j)
        if s>=1: return False
        phi=beta*(1-s)*r*m[i]*m[j]*(0.5 if i==j else 1)
        def forced(A,B):
            for k in range(n): add(A,k,(2 if k==A else 1)*beta*r*m[B]*d[B,k]*W[A,k])
        forced(j,i)
        if i!=j: forced(i,j)
        gn[i]+=phi/m[i]; gn[j]+=phi/m[j]
        def cls(A,B):
            if rule=='exact': return (np.arange(n)==B)&(W[A]>1e-6)
            return (np.abs(x-x[B])<DEL)&(W[A]>1e-6)
        def put(A,B,w,ok):
            if w<=0: return
            z=np.where(ok,m*W[A]*(1 if rule=='uniform' else np.exp(LAM*(need-need[ok].max()))),0); z/=z.sum()
            for k in range(n):
                if z[k]>0:
                    f=phi*w*z[k]; add(A,k,f/(m[A]*m[k]*(0.5 if A==k else 1))); gn[A]-=f/m[A]; gn[k]-=f/m[k]
        # class of the partner first; if it is exhausted the claims go to the other end, and only then to anybody
        sp=1/(1+np.exp(-LAM*(need[i]-need[j]))); ci,cj=cls(i,j),cls(j,i)
        if not ci.any() and not cj.any(): ci,cj=W[i]>1e-6,W[j]>1e-6
        if not ci.any(): sp=0.
        elif not cj.any(): sp=1.
        if i==j: put(i,i,1,ci)
        else: put(i,j,sp,ci); put(j,i,1-sp,cj)
        dd.append((i,j,r))
    h=dt
    q=np.abs(gn).max()*LAM
    if q*h>QS: h=QS/q
    neg=g<0; lim=np.where(neg&(W>1e-6),.3*W/np.where(neg,-g,1),9).min(); h=min(h,max(lim,1e-6))
    W=np.maximum(0,W+g*h); need=need+gn*h
    for i,j,r in dd:
        d[i,j]+=r*h
        if i!=j: d[j,i]=d[i,j]
    return h
HH=float(sys.argv[9]) if len(sys.argv)>9 else 2e-3
def until(pairs,cond,name,dt=HH):
    c=0
    while not cond():
        h=play(pairs() if callable(pairs) else pairs,dt)
        if not h: print('   stopped',name); break
        c+=1
        if c>400000: print('   too long',name); break
    x=lev(); print('%-34s'%name,'levels',' '.join('%s %.3f'%z for z in zip(names,x)),'| need',' '.join('%.3f'%z for z in need),'| S(I0,I1)=%.3f'%S(I0,I1),flush=True)
g=2.5*DEL
def L(i): return lev()[i]
# 1. surplus for A1 and A0: auxiliary centres star on them, their leaves are closed among themselves by forced claims
for K,A in ((K1,A1),(K0,A0)): until([(K,A,1.)],lambda: L(K)>.4*np.sqrt(a),'K stars into %s'%names[A]); until([(K,F,1.)],lambda: L(K)>.5,'K goes on into F: surplus')
# 2. mark A0 and I0 (another level than F, A1)
until([(A0,F,1.)],lambda: L(A0)>L(F)+g,'mark A0'); until([(I0,F,1.)],lambda: L(I0)>L(F)+g,'mark I0')
if cr>0: until([(D0,F,1.)],lambda: L(D0)>=L(I0),'mark D0')
# 3. I1 stars into A1; F is kept at the level of A1 (it looks the same and is needier)
def withF(I,A):
    def f():
        r=[(I,A,1.)]
        D=D1 if I==I1 else D0
        if cr>0 and W[D,F]>2e-3 and L(D)<L(I)+.2*DEL: r.append((D,F,1.3))
        if L(F)<L(A)-.05*DEL: r.append((F,F,.5))
        return r
    return f
until([(F,F,1.)],lambda: L(F)>=L(A1),'F to level of A1')
until(withF(I1,A1),lambda: L(I1)>X,'hidden star I1 -> A1')
# 4. F moves on to the level of A0; I0 stars into A0
until([(F,F,1.)],lambda: L(F)>=max(L(A0),L(A1)+g),'F to level of A0')
until([(A0,F,1.)],lambda: L(A0)>=L(F)-.05*DEL,'A0 up to F')
until(withF(I0,A0),lambda: L(I0)>X or S(I0,I1)>1.02,'hidden star I0 -> A0')
print('W(I0,F) %.3f W(I0,A0) %.3f W(I0,A1) %.3f W(I1,F) %.3f W(I1,A1) %.3f W(I1,A0) %.3f W(I0,I1) %.3f  U(I0) %.3f U(I1) %.3f'%(W[I0,F],W[I0,A0],W[I0,A1],W[I1,F],W[I1,A1],W[I1,A0],W[I0,I1],W[I0]@m,W[I1]@m))
