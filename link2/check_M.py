# Two stars w,u against a class J, free claims as in rule M of link2.tex: uniform in (current class of the leaf) x star. Real random claims, rows of w and u only.
# Maker: random plans; J = hidden atoms (some tiny); in each step one star makes many plays in one atom; a class is split only AFTER such a step.
# memory=1: classes are only refined (rule M).  Control 1, memory=0: at each step the classes are those that Maker likes best: {atom of the leaf + big atom}, rest.
# Control 2, adapt=1: rule M, but the leaves of one star are always taken from the open partners of the other one (such pairs are the exceptional ones of (c)).
# Prints the largest number of threats/q that the pair uw reaches while uw is open, and the largest S~ (survival numbers instead of real pairs), against 1-zeta.  python3 check_M.py
import numpy as np,math
def game(n,beta,rng,memory,adapt,plan=None):
    q=math.ceil(math.sqrt(beta*n));K=int(rng.integers(2,6));sz=rng.dirichlet(np.ones(K)*.6)
    if plan: K=3;sz=np.array([.9,.05,.05])
    at=np.searchsorted(np.cumsum(sz)[:-1],np.arange(n)/n,side='right');lab=np.zeros(n,int);nl=1
    op=np.ones((2,n),bool);p=np.ones((2,n));leaf=[[],[]];best=bestt=0.
    steps=[(0,1,10**9),(1,2,10**9)] if plan else [(int(rng.integers(2)),int(rng.integers(K)),int(rng.integers(1,q//3))) for _ in range(40)]
    for (s,a,m) in steps:
        if not memory: lab=np.where((at==a)|(at==0),1,0)
        for _ in range(m):
            f=(at==a)&op[s]
            if leaf[s]: f=f.copy(); f[leaf[s]]=False
            if adapt: f&=op[1-s]
            c=np.flatnonzero(f)
            if len(c)==0: break
            d=len(leaf[s])
            if d>=q: return 9,9,q
            y=int(rng.choice(c)); leaf[s].append(y)
            g=q-d; X=np.flatnonzero((lab==lab[y])&op[s]); X=X[X!=y]
            if len(X)>g: p[s][lab==lab[y]]*=1-g/(len(X)+1); X=rng.choice(X,g,replace=False)
            else: p[s][lab==lab[y]]=0
            op[s][X]=False
            r=(op[1][leaf[0]].sum()+op[0][leaf[1]].sum())/q; t=(p[1][leaf[0]].sum()+p[0][leaf[1]].sum())/q
            best=max(best,r);bestt=max(bestt,t)
        if memory: lab=np.unique(lab*K+(at==a),return_inverse=True)[1]
    return best,bestt,q
n=20000
for beta in (2.1,2.3,2.6):
    z=math.sqrt(1-2/beta);print('beta %.1f  1-zeta %.3f'%(beta,1-z))
    for name,mem,ad,pl,N in (('rule M, random plans',1,0,None,40),('control 1: no memory, plan of NOTES.md',0,0,1,3),('same plan against rule M',1,0,1,3),('control 2: adapted leaves',1,1,None,40)):
        rng=np.random.default_rng(5);R=[game(n,beta,rng,mem,ad,pl)[:2] for _ in range(N)]
        print('  %-40s games %2d  max threats/q %.3f  max S~ %.3f'%(name,N,max(r[0] for r in R),max(r[1] for r in R)),flush=True)
