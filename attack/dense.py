"""Adaptive Maker, dense version: a common trunk of macro plays; after EVERY trunk step Maker may launch any attack from a list, and Breaker does not know when or which.
usage: dense.py beta seed seconds K mu0 [M0] [l0] [close] [start.json]
Genome: masses m of K macro types (each has a tiny companion type K+k that moves with it until its own first play); trunk = list of (A,B,level);
attacks = list of [first trunk play after which it may start, plays], plays = list of (A,B,level), A or B may be a single tiny type.
close=1: Breaker may also close trunk pairs (exact void rule); close=0: he may not make a trunk play void, S <= v is demanded there all the time (more generous to Maker).
Scoring: LP with closing times taken from the parent tree (upper bound of the value, fast), then MILP for trees that look better (value and lower bound)."""
import sys,json,random,time,copy
from ptree import *
HT=.1;VMIN=.45
def build(g,ht=None,k=1):
    ht=ht or HT/k;K=g['K'];m=g['m']+[0.]*K
    def step(gr,sep,A,B):
        for t in A+B:
            if t>=K: sep=sep|{t}
        A_=tuple(A)+tuple(x+K for x in A if x<K and x+K not in sep);B_=tuple(B)+tuple(x+K for x in B if x<K and x+K not in sep)
        if any(x in B_ for x in A_) and set(A_)!=set(B_): return None
        if len({gr[x] for x in A_})>1 or len({gr[x] for x in B_})>1: return None
        key={};ng=[]
        for x in range(2*K): ng.append(key.setdefault((gr[x],x in A_,x in B_),len(key)))
        return A_,B_,ng,sep,max(sum(m[x] for x in A_),sum(m[x] for x in B_))
    def attack(gr,sep,plays):
        r=step(gr,sep,*plays[0][:2])
        if r is None: raise ValueError
        A_,B_,ng,sp,mb=r;l=plays[0][2];n1=int(np.ceil(l/.1*k-1e-9));fr=[1./n1]*n1
        return (A_,B_,l/mb,fr,[attack(ng,sp,plays[1:])] if len(plays)>1 else [])
    def trunk(i,gr,sep):
        A,B,l=g['trunk'][i];r=step(gr,sep,A,B)
        if r is None: raise ValueError
        A_,B_,ng,sp,mb=r;n=max(1,int(np.ceil(l/ht-1e-9)));node=[trunk(i+1,ng,sp)] if i+1<len(g['trunk']) else []
        for j in range(n):
            ch=[]
            for i0,pl in g['attacks']:
                if i>=i0:
                    try: ch.append(attack(ng,sp,pl))
                    except ValueError: pass      # attack not possible here (sets no longer single groups)
            node=[(A_,B_,l/mb/n,1,ch+node,bool(g['close']))]
        return node[0]
    try: return m,[trunk(0,[0]*2*K,frozenset())]
    except ValueError: return None
def ok(g,mu0,M0,l0):
    if min(g['m'])<mu0 or not g['trunk'] or len(g['trunk'])>4 or not 1<=len(g['attacks'])<=5: return False
    if any(len(a[1])>4 or not a[1] for a in g['attacks']): return False
    A,B,l=g['trunk'][0]
    if min(sum(g['m'][x] for x in A),sum(g['m'][x] for x in B))<M0 or l<l0 or sum(p[2] for p in g['trunk'])>1.6: return False
    b=build(g)
    if b is None: return False
    def cnt(t): return sum(1+cnt(n[4]) for n in t)
    def leaves(t): return sum((n[2]>0)+leaves(n[4]) for n in t)
    return cnt(b[1])>sum(1 for _ in g['trunk']) and cnt(b[1])<130
def rset(r,K): return sorted(r.sample(range(K),r.choice([1,1,1,2]) if K>2 else 1))
def rplay(r,K,tiny):
    if tiny and r.random()<.65: return [[K+r.randrange(K)],rset(r,K),r.uniform(.05,.9)]
    a=rset(r,K)
    if r.random()<.1: return [a,list(a),r.uniform(.05,.6)]
    rest=[x for x in range(K) if x not in a];return [a,sorted(r.sample(rest,r.randint(1,len(rest)))),r.uniform(.05,.7)]
def fresh(r,K,mu0,M0,l0,close):
    while True:
        w=[r.gammavariate(.8,1) for _ in range(K)];s=sum(w);m=[mu0+(1-K*mu0)*x/s for x in w]
        g=dict(K=K,m=m,close=close,trunk=[rplay(r,K,False) for _ in range(r.randint(1,3))],attacks=[[0,[rplay(r,K,True) for _ in range(r.randint(1,3))]] for _ in range(r.randint(1,3))])
        if ok(g,mu0,M0,l0): return g
def mutate(r,g,mu0,M0,l0):
    K=g['K']
    for _ in range(300):
        q=copy.deepcopy(g);P=[p for p in q['trunk']]+[p for a in q['attacks'] for p in a[1]];st=False
        for _ in range(r.choice([1,1,2,3])):
            u=r.random()
            if u<.25: i,j=r.sample(range(K),2);t=r.choice([.01,.05,.15])*r.random();q['m'][i]+=t;q['m'][j]-=t
            elif u<.65: p=r.choice(P);p[2]=min(1.1,max(.02,p[2]*(1+r.gauss(0,1)*r.choice([.03,.1,.4]))))
            elif u<.73: a=r.choice(q['attacks']);i=r.randrange(len(a[1]));a[1][i]=rplay(r,K,True);st=True
            elif u<.80: a=r.choice(q['attacks']);a[1].insert(r.randint(0,len(a[1])),rplay(r,K,True));st=True
            elif u<.85: a=r.choice(q['attacks']);del a[1][r.randrange(len(a[1]))];st=True
            elif u<.89: q['attacks'].append([r.randrange(len(q['trunk'])),[rplay(r,K,True) for _ in range(r.randint(1,3))]] if r.random()<.5 else copy.deepcopy(r.choice(q['attacks'])));st=True
            elif u<.92: del q['attacks'][r.randrange(len(q['attacks']))];st=True
            elif u<.95: q['trunk'].insert(r.randint(0,len(q['trunk'])),rplay(r,K,False));st=True
            elif u<.97: del q['trunk'][r.randrange(len(q['trunk']))];st=True
            elif u<.99 and q['trunk']: i=r.randrange(len(q['trunk']));q['trunk'][i]=rplay(r,K,False);st=True
            else: a=r.choice(q['attacks']);a[0]=r.randrange(max(1,len(q['trunk'])));st=True
            if not q['attacks'] or any(not a[1] for a in q['attacks']) or not q['trunk']: break
            P=[p for p in q['trunk']]+[p for a in q['attacks'] for p in a[1]]
        if min(q['m'])<=0: continue
        try:
            if ok(q,mu0,M0,l0): return q
        except (ValueError,IndexError): pass
    return copy.deepcopy(g)
def milp(g,beta,tl=15,k=1,vmin=None,gap=5e-3):
    m,t=build(g,k=k);T=Tree(beta,m,t,vmin=VMIN if vmin is None else vmin);v,b=T.solve(tl,gap)
    if v>9: v=max(b,1.001) if b>1 else 9.
    return v,b,T
def quick(g,beta,cl):
    m,t=build(g);T=Tree(beta,m,t,vmin=VMIN);v,_=T.solve(10,fixz=T.fixed(cl));return v
if __name__=='__main__':
    a=sys.argv;beta=float(a[1]);seed=int(a[2]);secs=float(a[3]);K=int(a[4]);mu0=float(a[5]);M0=float(a[6]) if len(a)>6 else 0.;l0=float(a[7]) if len(a)>7 else .05;close=int(a[8]) if len(a)>8 else 1
    r=random.Random(seed);t0=time.time();ns=0;nq=nm=0
    while time.time()-t0<secs:
        if len(a)>9: best=json.load(open(a[9]))
        else:
            c=[]
            for _ in range(8):
                g=fresh(r,K,mu0,M0,l0,close);v,b,T=milp(g,beta,4);nm+=1;c.append((min(v,b+.02),len(c),g))
            best=max(c)[2]
        bv,bb,T=milp(best,beta);cl=T.closing() if T.x is not None else {};stall=0;nm+=1
        while stall<250 and time.time()-t0<secs:
            q=mutate(r,best,mu0,M0,l0);nq+=1;v=quick(q,beta,cl)      # upper bound of the value of q
            if v<=bv+1e-6: stall+=1;continue
            v,b,T=milp(q,beta);nm+=1;v=min(v,b+.01)
            if v>bv+1e-6:
                stall=0 if v>bv+5e-4 else stall+1
                best,bv,bb=q,v,b
                if T.x is not None: cl=T.closing()
            else: stall+=1
        ns+=1;print('beta %g seed %d K %d mu0 %g M0 %g l0 %g close %d: start %d value %.4f bound %.4f evals %d milps %d time %.0f'%(beta,seed,K,mu0,M0,l0,close,ns,bv,bb,nq,nm,time.time()-t0),json.dumps({k:([round(x,4) for x in v] if k=='m' else v) for k,v in best.items()}),flush=True)
