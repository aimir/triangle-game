"""Independent forward simulation (no optimiser, no code shared with ptree.py) of the control: Breaker puts all free claims on the played pair.
Then a single line of play is deterministic, so S > 1 at an open pair is a win against that rule.   usage: fwd.py [beta ...]"""
import sys
import numpy as np
def run(be,m,plays,h):
    m=np.array(m);K=len(m);d=np.zeros((K,K));F=np.ones((K,K));top=0.
    for A,B,l in plays:                      # l = increase of d on A x B
        n=max(1,round(l/h));dd=l/n
        for _ in range(n):
            rho=np.maximum(0,1-be*(d*m)@d);Fb=np.where(rho>1e-9,F,0);T=(d*m)@Fb;S=T+T.T
            P=[(a,b) for a in A for b in B if F[a,b]>1e-9 and rho[a,b]>1e-9]
            if not P: break
            top=max(top,max(S[a,b] for a,b in P))
            if top>1: return top,d
            for a,b in P:
                D=np.zeros((K,K));D[a,b]=D[b,a]=dd;d=d+D
                F[a,b]=max(0,F[a,b]-be*(1-S[a,b])*dd/rho[a,b]);F[b,a]=F[a,b]
    return top,d
if __name__=='__main__':
    m=[.05,.558,.261,.131];m[1]=1-m[0]-m[2]-m[3]
    for be in [float(x) for x in sys.argv[1:]] or [2.02,2.1,2.3]:
        for name,pl in (('first tree, line 1',[((1,),(2,3),1.),((2,3),(0,),1.)]),('first tree, line 3',[((1,),(2,3),1.),((3,),(0,),1.)]),('first tree, line 4',[((1,),(2,3),1.),((2,),(0,),1.)]),('first tree, line 2',[((1,),(2,3),1.),((3,),(3,),1.)])):
            r=[]
            for cut in (.392,):
                for h in (.002,.0005): r.append(run(be,m,[(pl[0][0],pl[0][1],cut/.558),(pl[1][0],pl[1][1],8.)],h)[0])
            print('beta',be,name,'largest S at an open played pair, two step sizes',*['%.4f'%x for x in r])
    # tiny star, exact answer 1-sqrt(1-2/beta), below 1 for beta>2
    for be in (1.95,2.02,2.05): print('tiny star beta',be,'%.4f'%run(be,[1e-7,1-1e-7],[((0,),(1,),1.05)],.0005)[0],'exact %.4f'%(1-np.sqrt(max(0,1-2/be))))
