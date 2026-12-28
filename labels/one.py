# one-label rule: state a in [0,1], load M<=phi(a). Constraint a2 G(a1)+a1 G(a2)<=beta; -da/dphi=G(a)-beta*phi; Breaker wins if a reaches 0 (phi stays finite).
# maximise the smallest slack: SLP on G for min over the path; objective: minimise phi at a=0
import numpy as np,sys
from scipy.optimize import linprog
N=80;ag=np.linspace(1,0,N+1);d=1/N
def path(G,b):
    ph=[0.]
    for k in range(N):
        am=k
        s=(G[k]+G[k+1])/2-b*ph[-1]
        if s<=1e-3:return None,k
        # implicit midpoint-ish: two half steps
        p1=ph[-1]+d/2/s
        s2=(G[k]+G[k+1])/2-b*p1
        if s2<=1e-3:return None,k
        ph.append(ph[-1]+d/s2)
    return np.array(ph),N
I,J=np.triu_indices(N+1)
A=np.zeros((len(I),N+1));A[np.arange(len(I)),I]+=ag[J];A[np.arange(len(I)),J]+=ag[I]
def solve(b,G0,it=60):
    G=G0.copy();tr=.3
    ph,k=path(G,b)
    if ph is None:return None,G
    best=ph[-1]
    for t in range(it):
        g=np.zeros(N+1);e=1e-5
        for i in range(N+1):
            H=G.copy();H[i]+=e;p,_=path(H,b)
            if p is None:g[i]=0
            else:g[i]=(p[-1]-best)/e
        r=linprog(g,A_ub=A,b_ub=np.full(len(I),b)-A@G,bounds=[(-tr,tr)]*(N+1),method='highs')
        if r.status!=0:break
        H=G+r.x;p,_=path(H,b)
        if p is not None and p[-1]<best-1e-7:G=H;best=p[-1];tr*=1.3
        else:tr*=.5
        if tr<1e-4:break
    return best,G
b=3.6;G=b*(1-ag/2)
print('start',path(G,b)[0][-1])
while b>2:
    v,H=solve(b,G)
    if v is None:break
    G=H;print('beta %.3f phi(0)=%.4f  G at a=1,.9,.75,.5,.25,0:'%(b,v),np.round(G[[0,N//10,N//4,N//2,3*N//4,N]],3),flush=True)
    step=.1 if v<.75 else .04 if v<.9 else .015
    nb=b-step
    G=G*nb/b
    if path(G,nb)[0] is None:
        nb=b-step/4;G=H*nb/b
        if path(G,nb)[0] is None:print('stop near',b);break
    b=nb
