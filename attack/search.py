"""Random search + hill climbing over trees of Maker plays; every tree is scored by Breaker's BEST placement for that tree (ptree.py, MILP).
usage: search.py beta seed seconds nmacro ntiny mu0 l0 [hstep] [mode] [start.json|-] [M0] [number of special tiny types] [CAP]
 mu0 = smallest mass of a macro type, l0 = smallest level of the first play (keeps the search away from the plain star from the empty board).
 mode 'any': leaves may be tiny stars or plays among macro sets; 'macro': macro leaves only.
Genome: masses; parent (macro type) of every tiny type; list of nodes in tree order: node = [parentnode, A, B, level, ]; A, B sets of macro types or a single tiny type.
 level = gain of the vertices of the side whose partners are heavier, so density increase = level / max(m(A), m(B)).
"""
import sys,json,random,time,copy
from ptree import *
TWO=False;CAP=.93   # mode 'two': objective = two-sidedness 2*min(T_0(1),T_1(0)) of the open pair of types 0,1, with S <= CAP demanded at every play
NSP=0   # number of special tiny types (par = -1): never part of a macro group, closed only by their own plays, see ptree.py
M0=0.   # smallest mass of each side of the first play
def groups_ok(gen):
    """builds the tree; returns None if some play joins sets that are not single groups"""
    K=gen['K'];n=gen['n'];m=gen['m']+[0.]*n;kids={}
    for i,nd in enumerate(gen['nodes']): kids.setdefault(nd[0],[]).append(i)
    # tiny types travel with their parent until their own first play
    def rec(i,g,sep):
        p,A,B,l=gen['nodes'][i];ta=len(A)==1 and A[0]>=K
        if ta:
            t=A[0];A_=(t,);sep=sep|{t};C=[x for x in B]
        else: A_=tuple(A)+tuple(t for t in range(K,K+n) if t not in sep and gen['par'][t-K] in A)
        B_=tuple(B)+tuple(t for t in range(K,K+n) if t not in sep and gen['par'][t-K] in B)
        if any(x in B_ for x in A_) and set(A_)!=set(B_): return None
        if len({g[x] for x in A_})>1 or len({g[x] for x in B_})>1: return None
        key={};ng=[]
        for x in range(K+n):
            k=(g[x],x in A_,x in B_);key.setdefault(k,len(key));ng.append(key[k])
        mb=max(sum(m[x] for x in A_),sum(m[x] for x in B_))
        ch=[]
        for j in kids.get(i,[]):
            c=rec(j,ng,sep)
            if c is None: return None
            ch.append(c)
        return (A_,B_,l/mb,max(2,int(np.ceil(l/gen['h']))),ch)
    out=[]
    g0=[0]*(K+n)
    for i,p in enumerate(gen['par']):
        if p<0: g0[K+i]=i+1
    for i in kids.get(-1,[]):
        c=rec(i,g0,frozenset())
        if c is None: return None
        out.append(c)
    return m,out
def randplay(r,K,n,tinyok):
    if tinyok and n and r.random()<.6: return [r.randrange(K,K+n)],[r.randrange(K)] if r.random()<.8 else sorted(r.sample(range(K),min(K,2)))
    k=r.random();a=r.sample(range(K),r.choice([1,1,1,2]) if K>2 else 1)
    if k<.15: return sorted(a),sorted(a)
    rest=[x for x in range(K) if x not in a];b=r.sample(rest,min(len(rest),r.choice([1,1,1,2,K])));return sorted(a),sorted(b)
def fresh(r,K,n,mu0,l0,h,mode):
    while True:
        w=[r.gammavariate(.8,1) for _ in range(K)];s=sum(w);m=[mu0+(1-K*mu0)*x/s for x in w]
        N=r.randint(2,7);nodes=[]
        for i in range(N):
            A,B=randplay(r,K,n,i>0 and mode=='any');p=-1 if i==0 else (i-1 if r.random()<.6 else r.randrange(i));nodes.append([p,A,B,max(l0 if i==0 else .05,r.random()*.8)])
        g=dict(K=K,n=n,m=m,par=[-1 if i<NSP else r.randrange(K) for i in range(n)],nodes=nodes,h=h)
        if valid(g,mu0,l0): return g
def valid(g,mu0,l0):
    if min(g['m'])<mu0-1e-9 or not g['nodes'] or g['nodes'][0][3]<l0-1e-9: return False
    if any(nd[0]==-1 for nd in g['nodes'][1:]) or sum(nd[3] for nd in g['nodes'])>8 or len(g['nodes'])>11: return False
    if M0>0 and min(sum(g['m'][x] for x in g['nodes'][0][q]) for q in (1,2))<M0: return False
    return groups_ok(g) is not None
def mutate(r,g,mu0,l0,mode):
    for _ in range(200):
        q=copy.deepcopy(g);K=q['K'];n=q['n']
        for _ in range(r.choice([1,1,2,3])):
            k=r.random()
            if k<.25:
                i,j=r.sample(range(K),2);t=r.choice([.01,.03,.1])*r.random();q['m'][i]+=t;q['m'][j]-=t
            elif k<.6: nd=r.choice(q['nodes']);nd[3]=min(1.2,max(.03,nd[3]*(1+r.gauss(0,1)*r.choice([.02,.1,.3]))))
            elif k<.7: nd=r.choice(q['nodes']);A,B=randplay(r,K,n,nd is not q['nodes'][0] and mode=='any');nd[1],nd[2]=A,B
            elif k<.82: A,B=randplay(r,K,n,mode=='any');q['nodes'].append([r.randrange(len(q['nodes'])) if r.random()<.5 else len(q['nodes'])-1,A,B,r.random()*.8+.05])
            elif k<.92 and len(q['nodes'])>1:
                i=r.randrange(1,len(q['nodes']));p=q['nodes'][i][0];del q['nodes'][i]
                for nd in q['nodes']:
                    if nd[0]==i: nd[0]=p
                    elif nd[0]>i: nd[0]-=1
            elif n>NSP: q['par'][r.randrange(NSP,n)]=r.randrange(K)
        if valid(q,mu0,l0): return q
    return copy.deepcopy(g)
def score(g,beta,tl=6):
    m,tr=groups_ok(g);T=Tree(beta,m,tr,target=(0,1) if TWO else None,cap=CAP,special=[g['K']+i for i,p in enumerate(g['par']) if p<0]);v,b=T.solve(tl,5e-3);return v,b,T
if __name__=='__main__':
    a=sys.argv;beta=float(a[1]);seed=int(a[2]);secs=float(a[3]);K=int(a[4]);n=int(a[5]);mu0=float(a[6]);l0=float(a[7]);h=float(a[8]) if len(a)>8 else .12;mode=a[9] if len(a)>9 else 'any'
    if len(a)>11: M0=float(a[11])
    if len(a)>12: NSP=int(a[12])
    if len(a)>13: CAP=float(a[13])
    if mode=='two': TWO=True;mode='any'
    r=random.Random(seed);t0=time.time();ev=0;res=[]
    while time.time()-t0<secs:
        if len(a)>10 and a[10]!='-': best=json.load(open(a[10]));best['h']=h
        else:
            c=[]
            for _ in range(12):
                g=fresh(r,K,n,mu0,l0,h,mode);v,b,_T=score(g,beta,3);ev+=1;c.append((min(v,1.6) if v<9 else b,g))
            best=max(c,key=lambda x:x[0])[1]
        bv,bb,_T=score(best,beta);ev+=1;stall=0
        if bv>9: bv=bb
        while stall<150 and time.time()-t0<secs:
            q=mutate(r,best,mu0,l0,mode);v,b,_T=score(q,beta);ev+=1
            if v>9: v=b
            v=min(v,b+.02)          # do not trust values whose bound is far below
            if v>=bv-1e-6 and v>bv-1e-6:
                if v>bv+5e-4: stall=0
                else: stall+=1
                best,bv,bb=q,v,b
            else: stall+=1
        res.append(bv);print('beta %g seed %d K %d+%d mu0 %g l0 %g h %g %s M0 %g sp %d: start %d value %.4f bound %.4f evals %d time %.0f'%(beta,seed,K,n,mu0,l0,h,'two' if TWO else mode,M0,NSP,len(res),bv,bb,ev,time.time()-t0),json.dumps({k:([round(x,4) for x in v] if k=='m' else [[z[0],z[1],z[2],round(z[3],4)] for z in v] if k=='nodes' else v) for k,v in best.items()}),flush=True)
