"""Re-evaluates the best tree of a search output at finer steps, at other beta, and branch by branch (= Breaker told the branch in advance).
usage: refine.py file [count]      (file = output of search.py or local.py)"""
import sys,json,re
import search,local
from ptree import *
def load(f):
    L=[]
    for z in open(f):
        i=z.find('{');h=z[:i]
        if i<0 or 'evals' not in h: continue
        v=float(re.search(r'(?:value|best) ([\d.naninf]+)',h).group(1));L.append((v,float(re.search(r'beta ([\d.]+)',h).group(1)),json.loads(z[i:]),h))
    return sorted(L,key=lambda x:-x[0])
def tree(g):
    if 'hs' in g: m,t=local.build(g);sp=[g['K']] if g['res'] else []
    else: m,t=search.groups_ok(g);sp=[g['K']+i for i,p in enumerate(g['par']) if p<0]
    return m,t,sp
def ref(t,k): return [n[:5]+(ref(n[5],k),) if n[0]=='R' else (n[0],n[1],n[2],n[3]*k,ref(n[4],k)) for n in t]
def paths(t):
    out=[]
    for n in t:
        ch=n[5] if n[0]=='R' else n[4]
        for p in (paths(ch) or [[]]): out.append([n[:-1]+(p,)])
    return out
def ev(beta,m,t,sp,tl): v,b=Tree(beta,m,t,special=sp).solve(tl,2e-3);return '%.4f(%.4f)'%(v if v<9 else 9.,min(b,9.))
if __name__=='__main__':
    for v,beta,g,h in load(sys.argv[1])[:int(sys.argv[2]) if len(sys.argv)>2 else 1]:
        m,t,sp=tree(g);print(h[:75].strip(),'| masses',[round(x,3) for x in m])
        print('  value(bound) at steps h,h/2,h/4:',*[ev(beta,m,ref(t,k),sp,25) for k in (1,2,4)],' exact star %.4f'%(1-np.sqrt(max(0,1-2/beta))))
        ps=[Tree(beta,m,ref(p,2),special=sp).solve(8,2e-3)[0] for p in paths(t)]
        print('  branch known in advance (h/2): largest value %.4f over %d branches'%(max(ps),len(ps)),flush=True)
