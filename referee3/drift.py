# Referee: checks the drift formula behind (C2) and the bookkeeping of the state lemma by exact one-turn updates.
# For random s,s' in S, h,h' from the LP, q=1e7: M+=y'/q, y*=exp(-h/(qG)), z=y/N(M).  Verify q(G(s+)-G(s)) >= h'-1+y'M (up to O(1/q)) and z+<=1.
import numpy as np, sys
sys.argv=[sys.argv[0],sys.argv[1],'0','1'];src=open('minslack.py').read().split("rng=np.random")[0];exec(src)
rng=np.random.default_rng(3);q=1e7;w1=w2=9;n=0
def Gz(A,Z):return pt(A,Z)[4]
def N(A):return pt(A,1.)[2]
def pick():
    A=rng.choice(a[:-1]) if rng.random()<.4 else rng.random()*.98;r=rng.random();Z=1. if r<.4 else (rng.choice(z) if r<.7 else rng.random());return A,Z
while n<8000:
    s,t=pt(*pick()),pt(*pick())
    if min(s[4],t[4])<1e-3:continue
    M=[[1,1,1]];b=[1-t[2]*s[0]-s[2]*t[0]]
    for x,y,k in((s,t,0),(t,s,1)):
        for ga,gz in x[5]:
            r=[0,0,1];r[1-k]=1;r[k]=x[1]*gz/x[4];M.append(r);b.append(1-y[2]*x[0]+y[2]*ga+x[1]*gz*x[3]*y[2])
        if x[1]==1:r=[0,0,1];r[k]=-1;M.append(r);b.append(-x[3]*x[4]*y[2])
    # a random feasible point, not only the most comfortable one
    c=rng.normal(size=2);R=linprog([c[0],c[1],0],A_ub=M,b_ub=b,bounds=[(0,None),(0,None),(5e-5,1)],method='highs')
    if R.status:print('infeasible at',s[:2],t[:2]);break
    h,k,e=R.x;n+=1
    for x,y,hx,hy in((s,t,h,k),(t,s,k,h)):
        A2=x[0]+y[2]/q;y2=x[2]*np.exp(-hx/(q*x[4]));z2=y2/N(A2)
        w2=min(w2,q*(1-z2)) if x[1]==1 else w2
        w1=min(w1,q*(Gz(A2,min(z2,1.))-x[4])-(hy-1+y[2]*x[0]))
print('pairs',n,'min of q*dG-(h\'-1+y\'M): %.3e (slack demanded 5e-5); min of q(1-z+) at z=1: %.3e'%(w1,w2))
