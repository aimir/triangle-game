# Referee: how large is the double-precision error of kappa=z*dLambda/dz/G in the authors' block constants?  exact rationals vs doubles, on random blocks
import sys,random
from fractions import Fraction as F
tok=open(sys.argv[1]).read().split();I,J=int(tok[0]),int(tok[1]);t=tok[2:];A=t[:I+1];Z=t[I+1:I+J+2];L=t[2*I+J+3:];random.seed(1)
def kap(num,i,j,d,ku,kw):
    a=[num(x) for x in A[i:i+2]];z=[num(x) for x in Z[j:j+2]];l=[[num(L[(i+s)*(J+1)+j+r]) for r in (0,1)] for s in (0,1)];n=2**d
    if num is float:
        a0,a1,z0,z1=a[0],a[1],z[0],z[1]
        for b in range(d-1,-1,-1):
            m=(a0+a1)/2;(a0,a1)=(m,a1) if ku>>b&1 else (a0,m);m=(z0+z1)/2;(z0,z1)=(m,z1) if kw>>b&1 else (z0,m)
    else:
        a0=a[0]+(a[1]-a[0])*F(ku,n);a1=a[0]+(a[1]-a[0])*F(ku+1,n);z0=z[0]+(z[1]-z[0])*F(kw,n);z1=z[0]+(z[1]-z[0])*F(kw+1,n)
    u=[(x-a[0])/(a[1]-a[0]) for x in (a0,a1)];w=[(x-z[0])/(z[1]-z[0]) for x in (z0,z1)]
    la=[(l[0][0]*(1-x)+l[1][0]*x)*(1-y)+(l[0][1]*(1-x)+l[1][1]*x)*y for x in u for y in w]
    G=(1-a0)*(1-a0)/2-min(la);dz=min(((l[0][1]-l[0][0])*(1-x)+(l[1][1]-l[1][0])*x)/(z[1]-z[0]) for x in u)
    return G,(z0*dz/G if G!=0 else None)
W=0;WG=None;n=0
for _ in range(400000):
    i=random.randrange(17,I) if random.random()<.8 else random.randrange(I);j=random.randrange(J);d=random.randrange(0,9);ku=random.randrange(2**d);kw=random.randrange(2**d)
    g,k=kap(float,i,j,d,ku,kw)
    if g<=0 or k is None or k<30:continue
    G,K=kap(F,i,j,d,ku,kw);n+=1
    if G<=0:print('sign flip',i,j,d,ku,kw,g,float(G));continue
    e=abs(min(1e3,k)-min(F(1000),K))
    if e>W:W=e;WG=(i,j,d,g,k)
print('blocks with kappa>=30 tested',n,'largest error of capped kappa %.2e'%float(W),WG)
