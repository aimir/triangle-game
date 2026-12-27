import numpy as np,time,sys
from fl import *
# V1: B1,B2 raised together on Y classes, then U1 on B1, then U2 on B2; U2 hidden in R until its stage
def v1(bm,um,c,a,k=4,s2=6,sub=1,Ym=None,hide=True):
    Y=1-2*bm-2*um if Ym is None else Ym
    R=1-2*bm-2*um-Y
    # types: U1 U2 B1 B2 R Y1..Yk
    K=5+k; wy=np.array([2*(1-(j+.5)/k*c) for j in range(k)]);wy=wy/wy.sum()*Y
    m=[um,um,bm,bm,max(R,1e-6)]+list(wy)
    plays=[];tau=[];cls=[]
    c0=[0,0,1,1,0]+list(range(10,10+k))
    for j in range(k):
        for q in range(sub): plays.append([(2,5+j),(3,5+j)]);tau.append([bm*c/k/sub]*2);cls.append(c0)
    c1=[0,9 if not hide else 8,1,2,8]+list(range(10,10+k))
    for q in range(s2): plays.append([(0,2)]);tau.append([um*a/s2]);cls.append(c1)
    c2=[0,9,1,2,8]+list(range(10,10+k))
    for q in range(s2): plays.append([(1,3)]);tau.append([um*a/s2]);cls.append(c2)
    return Model(K,cls,plays),m,tau
if __name__=='__main__':
    for bm,um,c in ((.1,.05,.25),(.15,.1,.25),(.1,.05,.35),(.15,.05,.4),(.1,.1,.3)):
        M,m,tau=v1(bm,um,c,.52);T=M.T;x=M.levels(m,tau)[-1].sum(1)
        t0=time.time()
        r=[M.solve(m,tau,2.02,('T',[(0,1,T,md)])) for md in 'CS']
        print(bm,um,c,'levels',np.round(x,3),'z C,S',np.round(r,4),'time',round(time.time()-t0,2))
        r=[(t,round(M.solve(m,tau,2.02,('X',t,*M.plays[t-1][0])),4)) for t in range(1,T+1)]
        print('  exhaust',r,round(time.time()-t0,2))
