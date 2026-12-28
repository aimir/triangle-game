"""Best tree of a dense.py output at steps h, h/2, h/4 (same tree, same launch moments: every step of the tree is divided), optionally at another beta.
usage: refdense.py file [beta] [seconds per solve]"""
import sys,json
from ptree import *
import dense
from refine import ref
def best(f):
    L=[(float(z.split('value ')[1].split()[0]),float(z.split()[1]),json.loads(z[z.find('{'):])) for z in open(f) if '{' in z];return max(L,key=lambda x:x[0])
VM=float(sys.argv[4]) if len(sys.argv)>4 else 0.   # vmin of ptree.py; only 0 lets every closed play stop
if __name__=='__main__':
    v,be,g=best(sys.argv[1]);be=float(sys.argv[2]) if len(sys.argv)>2 else be;tl=float(sys.argv[3]) if len(sys.argv)>3 else 25
    m,t=dense.build(g);print(sys.argv[1],'found %.4f'%v,'beta',be,'masses',[round(x,3) for x in g['m']],'trunk',[(a,b,round(l,3)) for a,b,l in g['trunk']],'close',g['close'])
    for a in g['attacks']: print('   attack from play',a[0],[(x,y,round(l,3)) for x,y,l in a[1]])
    mu=min(g['m']);z2=max(0,1-2/be)
    for k in (1,2,4):
        T=Tree(be,m,ref(t,k),vmin=VM);print('   steps/%d: value %.4f bound %.4f'%((k,)+T.solve(tl,3e-3)),flush=True)
    print('   star of the smallest mass, guess 1-sqrt(zeta^2+mu/2) = %.4f, tiny star %.4f'%(1-np.sqrt(z2+mu/2),1-np.sqrt(z2)))
