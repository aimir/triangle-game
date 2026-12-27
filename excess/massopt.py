# Random search: largest typical S(I,J) for a given mass mi of I and J (recheck.py model, separate choice per neighbour type).  args: beta mi seed seconds
import numpy as np,sys,time
from recheck import M
def go(b,mi,q,L=5,h=.002):
    mI0,mJ0,pI,pJ,mk,keep,x=q;m=[0,mi,mi]+[mI0]+[mk/L]*L+[mJ0]+[mk/L]*L;m[0]=1-sum(m)
    if m[0]<.3: return -1,''
    s=M(b,m);s.typ=keep;T0=[]
    for base,p in((3,pI),(4+L,pJ)):
        goal=[p]+[min(p,1.001-(1-p+k*(x-1+p)/L)) for k in range(L)];cur=[0.]*(L+1)
        while any(c<g-1e-12 for c,g in zip(cur,goal)):
            for a in range(L+1):
                if cur[a]<goal[a]-1e-12:
                    d=min(h,goal[a]-cur[a])
                    if s.play(base+a,0,d,None): cur[a]+=d
                    else: goal[a]=cur[a]
        T0.append(1-p)
    s.typ=0.
    for a,base,t0 in((1,3,T0[0]),(2,4+L,T0[1])):
        good=True
        for k,l in [(0,t0)]+[(k+1,(x-t0)/L) for k in range(L)]:
            for _ in range(int(np.ceil(l/h))):
                if not s.play(a,base+k,l/np.ceil(l/h),None): good=False;break
            if not good: break
    T=lambda i,j:(s.m*s.d[i]*s.W[:,j]).sum()
    return T(1,2)+T(2,1),'x %.3f %.3f neg %.0e W %.2f'%((s.m*s.d[1]).sum(),(s.m*s.d[2]).sum(),s.neg,s.W[1,2])
if __name__=='__main__':
    b,mi,seed,tl=float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]);r=np.random.default_rng(seed);t=time.time()
    q=np.array([.17,.05,.61,.77,.004+3*np.sqrt(mi),min(.3,.03+3*np.sqrt(mi)),.55]);f,i=go(b,mi,q);n=0;sg=.2
    while time.time()-t<tl:
        c=q*np.exp(sg*r.normal(size=7)*(r.random(7)<.5));c[2:4]=np.minimum(c[2:4],.9);c[5]=min(c[5],.6);c[6]=min(max(c[6],.4),.62);v,j=go(b,mi,c);n+=1
        if v>f: f,q,i=v,c,j
        elif n%25==0: sg=max(.03,sg*.8)
    print('beta %.3f mass %.0e best S %.4f %s params %s evals %d'%(b,mi,f,i,q.round(4),n),flush=True)
