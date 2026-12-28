"""Local search AROUND THE CRITICAL STAR: a tiny set s is played as a star on the whole board (value exactly 1-zeta for Breaker's best answer);
macro plays (sets of positive mass) and extra branches are inserted anywhere, and we look for a value above 1-zeta.
usage: local.py beta seed seconds K res hs hm [mu0]   K macro types; hs, hm = step (level) of tiny / macro plays
 res=0: ordinary tiny set of the group of all untouched vertices ('special' off; it moves with the macro types until its first play)
 res=1: exceptional vertex: after the first star play the pairs at s are resolved (node 'R' of ptree.py): 'plus' = open to s, 'minus' = closed to s; later claims by others never hit s.
Output: best value per start; every value is a true Maker guarantee for that tree at that step size (MILP bound printed)."""
import sys,json,random,time,copy
from ptree import *
def build(g):
    K=g['K'];m=g['m']+[0.];s=K;kids={}
    for i,nd in enumerate(g['nodes']): kids.setdefault(nd[0],[]).append(i)
    def rec(i,gr,on):   # on: s has been separated
        p,A,B,l=g['nodes'][i];A_=tuple(A);B_=tuple(B)
        if s in A_: on=True
        elif not on:
            if g['par'] in A_: A_+=(s,)
            if g['par'] in B_: B_+=(s,)
        if any(x in B_ for x in A_) and set(A_)!=set(B_): return None
        if len({gr[x] for x in A_})>1 or len({gr[x] for x in B_})>1: return None
        key={};ng=[]
        for x in range(K+1):
            k=(gr[x],x in A_,x in B_);key.setdefault(k,len(key));ng.append(key[k])
        if i==0 and g['res']: ng=[(ng[x],x in g['plus']) for x in range(K+1)]
        mb=max(sum(m[x] for x in A_),sum(m[x] for x in B_));ch=[]
        for j in kids.get(i,[]):
            c=rec(j,ng,on)
            if c is None: return None
            ch.append(c)
        if i==0 and g['res']:
            ch=[('R',s,sum(m[x] for x in g['plus']),tuple(g['plus']),tuple(x for x in range(K) if x not in g['plus']),ch)]
        h=g['hs'] if s in A_ and len(A_)==1 else g['hm']
        return (A_,B_,l/mb,max(1,int(np.ceil(l/h-1e-9))),ch)
    g0=[0]*(K+1)
    if g['res']: g0[s]=1
    c=rec(0,g0,bool(g['res']));return None if c is None else (m,[c])
def norm(g):
    if g['res']:
        x=g['nodes'][0][3];phi=min(1.,(1-x)**2+.02);P=g['plus'];sp=sum(g['m'][i] for i in P);sm=sum(g['m'][i] for i in range(g['K']) if i not in P)
        for i in range(g['K']): g['m'][i]*=(phi/sp if i in P else (1-phi)/sm)
    return g
def ok(g,mu0):
    if min(g['m'])<mu0: return False
    if len(g['nodes'])>13 or sum(1 for n in g['nodes'] if n[0]==-1)>1: return False
    if g['res'] and (g['nodes'][0][1]!=[g['K']] or len(g['nodes'][0][2])<g['K'] or g['nodes'][0][3]<.05): return False
    return build(g) is not None
def rplay(r,K,s):
    if r.random()<.4: return [s],sorted(r.sample(range(K),r.randint(1,K)))
    a=r.sample(range(K),r.choice([1,1,2]) if K>2 else 1)
    if r.random()<.15: return sorted(a),sorted(a)
    rest=[x for x in range(K) if x not in a]
    return sorted(a),sorted(r.sample(rest,r.randint(1,len(rest))))
def start(r,K,res,hs,hm,mu0):
    while True:
        m=[max(mu0*1.5,r.gammavariate(.7,1)) for _ in range(K)];t=sum(m);m=[x/t for x in m];s=K
        plus=sorted(r.sample(range(K),r.randint(1,K-1))) if res else []
        x=r.uniform(.1,.6)
        g=dict(K=K,m=m,par=r.randrange(K),nodes=[[-1,[s],list(range(K)),x],[0,[s],plus if res else list(range(K)),1.1-x]],res=res,plus=plus,hs=hs,hm=hm)
        if not res:   # sometimes a macro play comes first
            pass
        norm(g)
        if ok(g,mu0): return g
def mutate(r,g,mu0):
    K=g['K'];s=K
    for _ in range(300):
        q=copy.deepcopy(g);N=q['nodes']
        for _ in range(r.choice([1,1,2,2,3])):
            u=r.random()
            if u<.2:
                i,j=r.sample(range(K),2);t=r.choice([.01,.05,.2])*r.random();q['m'][i]+=t;q['m'][j]-=t
            elif u<.5: n=r.choice(N);n[3]=min(1.3,max(.01,n[3]*(1+r.gauss(0,1)*r.choice([.02,.1,.4]))))
            elif u<.75:   # insert a play on an edge of the tree; a star play may be cut in two
                i=r.randrange(len(N));A,B=rplay(r,K,s);l=r.choice([.05,.1,.3,.6])*(.3+r.random());cut=r.random()
                old=[n for n in N if n[0]==i];N.append([i,A,B,l]);j=len(N)-1
                if r.random()<.7:
                    for n in old: n[0]=j
                    if N[i][1]==[s] and r.random()<.7: N.append([j,list(N[i][1]),list(N[i][2]),N[i][3]*(1-cut)]);N[i][3]*=cut;[n.__setitem__(0,len(N)-1) for n in old]
            elif u<.85 and len(N)>2:
                i=r.randrange(1,len(N));p=N[i][0];del N[i]
                for n in N:
                    if n[0]==i: n[0]=p
                    elif n[0]>i: n[0]-=1
            elif u<.95: n=r.choice(N);n[1],n[2]=rplay(r,K,s)
            else: q['par']=r.randrange(K)
        if min(q['m'])<=0: continue
        norm(q)
        try:
            if ok(q,mu0): return q
        except RecursionError: pass
    return copy.deepcopy(g)
def topo(g):  # parents before children, node 0 = root
    return g
def score(g,beta,tl=8):
    m,tr=build(g);T=Tree(beta,m,tr,special=[g['K']] if g['res'] else []);v,b=T.solve(tl,2e-3)
    if v>9: v=min(b,9.)
    return min(v,b+.003),b,T
if __name__=='__main__':
    a=sys.argv;beta=float(a[1]);seed=int(a[2]);secs=float(a[3]);K=int(a[4]);res=int(a[5]);hs=float(a[6]);hm=float(a[7]);mu0=float(a[8]) if len(a)>8 else .02
    r=random.Random(seed);t0=time.time();ev=0;k=0;zz=1-np.sqrt(max(0,1-2/beta));allb=[]
    while time.time()-t0<secs:
        best=start(r,K,res,hs,hm,mu0);bv,bb,_=score(best,beta);base=bv;stall=0;ev+=1;nm=0
        while stall<400 and time.time()-t0<secs:
            q=mutate(r,best,mu0);v,b,_=score(q,beta);ev+=1;mac=sum(1 for n in q['nodes'] if n[1]!=[K])
            if v>bv+1e-6 or (v>=bv-1e-6 and mac>=nm):
                stall=0 if v>bv+3e-4 else stall+1
                best,bv,bb,nm=q,v,b,mac
            else: stall+=1
        k+=1;allb.append(bv)
        print('beta %g seed %d K %d res %d hs %g hm %g mu0 %g: start %d base %.4f best %.4f bound %.4f (1-zeta %.4f) macro plays %d evals %d time %.0f'%(beta,seed,K,res,hs,hm,mu0,k,base,bv,bb,zz,nm,ev,time.time()-t0),json.dumps({x:([round(y,4) for y in v] if x=='m' else [[n[0],n[1],n[2],round(n[3],4)] for n in v] if x=='nodes' else v) for x,v in best.items()}),flush=True)
