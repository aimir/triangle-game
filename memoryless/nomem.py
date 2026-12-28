# LP check of the claimed impossibility for symmetric memoryless rules F*(D).
# Unknowns on a grid of densities s=0..y: star of a fresh vertex a: on T only (A1=F_aT, C1=F_aO), on everything (f), and T x T uniform (F_TT, F_TO, F_OO).
# Used: monotone in every density; every play costs at most beta in total; star steps cost at most beta(1-x) in row a; star row mass <= beta/2 (1-x)^2.
import numpy as np
from scipy.optimize import linprog
def feas(beta,tau,y,N=40):
    s=np.linspace(0,y,N+1);n=N+1;ix=lambda k,i:k*n+i   # 0 A1,1 C1,2 f,3 FTT,4 FTO,5 FOO, last: slack
    nv=6*n+1;A=[];b=[]
    def add(c,r,sl=-1.):
        v=np.zeros(nv)
        for i,q in c: v[i]+=q
        v[-1]=sl;A.append(v);b.append(r)
    for i in range(n):
        for k in range(6):
            if i: add([(ix(k,i),1),(ix(k,i-1),-1)],0)
        add([(ix(2,i),1),(ix(0,i),-1)],0);add([(ix(2,i),1),(ix(1,i),-1)],0)      # full star >= star on T
        add([(ix(3,i),1),(ix(0,i),-1)],0);add([(ix(4,i),1),(ix(1,i),-1)],0)      # T x T >= star on T
        add([(ix(0,i),tau),(ix(1,i),1-tau)],beta/2*(1-tau*s[i])**2)
        add([(ix(2,i),1)],beta/2*(1-s[i])**2)
        if i:
            g=lambda x0,x1:beta*((x1-x0)-(x1*x1-x0*x0)/2)
            add([(ix(0,i-1),tau),(ix(0,i),-tau),(ix(1,i-1),1-tau),(ix(1,i),-(1-tau))],g(tau*s[i-1],tau*s[i]))
            add([(ix(2,i-1),1),(ix(2,i),-1)],g(s[i-1],s[i]))
            U=[(3,tau**2),(4,2*tau*(1-tau)),(5,(1-tau)**2)]
            add([(ix(k,i-1),w) for k,w in U]+[(ix(k,i),-w) for k,w in U],beta*tau**2*(s[i]-s[i-1]))
    bd=[(0,1)]*(6*n)+[(-1,None)]
    for k in range(6): bd[ix(k,0)]=(1,1)
    c=np.zeros(nv);c[-1]=1
    r=linprog(c,A_ub=np.array(A),b_ub=b,bounds=bd,method='highs');return r.fun
for beta in (2.0,2.01,2.02,2.03,2.032,2.04,2.06):
    print(beta,'needed violation %.2e'%feas(beta,.25,1/beta),' criterion 1/(16 beta) - (beta-2) = %.4f'%(1/(16*beta)-beta+2))
