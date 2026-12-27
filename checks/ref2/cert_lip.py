# Independent check of (A),(B). Table is parsed from theorem2.tex (not cert.txt) and compared with cert.txt.
# Method: exact closed-form antiderivatives (Fractions), point values enclosed with 40-digit decimal, rounded outward, values on a
# grid of points + rigorous per-piece Lipschitz constants (no per-cell monotonicity bound as in verify.py).
import re,os,sys
from fractions import Fraction as F
import numpy as np
from decimal import Decimal, getcontext
getcontext().prec=40   # Decimal division and exp are correctly rounded
D=os.path.dirname(os.path.abspath(__file__)); R=os.path.join(D,'..','..')
tex=open(os.path.join(R,'paper','theorem2.tex')).read()
body=tex[tex.index(r'\hline'):tex.index(r'\end{tabular}')].replace(r'\hline','').replace(r'\\','&')
tok=[t.strip() for t in body.split('&') if t.strip()]
assert len(tok)==75
T={int(tok[k]):(F(tok[k+1]),F(tok[k+2])) for k in range(0,75,3)}
C={int(l.split()[0]):(F(l.split()[1]),F(l.split()[2])) for l in open(os.path.join(R,'cert','cert.txt'))}
print('table entries',len(T),' equal to cert.txt:',T==C)
rho=[T[i][0] for i in range(25)]; e=[T[i][1] for i in range(25)]; H=F(33,800); nd=[i*H for i in range(25)]
assert nd[24]==F(99,100) and all(e[i]>nd[i] for i in range(25)) and min(rho)>=0
# exact integrals at nodes; inside piece i at offset x: int = c0 x + c1 x^2/2
G=[F(0)];P=[F(0)]
for i in range(24):
    G.append(G[-1]+H*((e[i]-nd[i])+(e[i+1]-nd[i+1]))/2); P.append(P[-1]+H*(rho[i]+rho[i+1])/2)
beta=1/G[-1]; print('int g =',G[-1],' beta0 =',beta, float(beta), 'equals claimed:',beta==F(40000000,18725949),' sqrt',float(beta)**.5,' <1.462^2:',beta<F(1462,1000)**2)
S=int(sys.argv[1]) if len(sys.argv)>1 else 400
h=H/S
def point(i,j):
    x=j*h; se=(e[i+1]-e[i])/H; sr=(rho[i+1]-rho[i])/H
    ig=G[i]+(e[i]-nd[i])*x+(se-1)*x*x/2; ip=P[i]+rho[i]*x+sr*x*x/2
    return nd[i]+x, e[i]+se*x, (rho[i]+sr*x)*(1-beta*ig), ip
pts=[];piece=[]
for i in range(24):
    for j in range(S+1): pts.append(point(i,j)); piece.append(i)     # nodes duplicated: each point belongs to one piece
up=lambda y: float((-(Decimal(y.numerator)/Decimal(y.denominator))).exp())*(1+2**-49)   # float upper bound of exp(-y)
a=np.array([float(p[0])*(1+2**-50) for p in pts]); E=np.array([float(p[1])*(1+2**-50) for p in pts]); r=np.array([float(p[2])*(1+2**-50) for p in pts])
N=np.array([up(beta*p[3]) for p in pts])
# Lipschitz constants on piece i:  |e'|, |N'|=beta rho N, |r'|<=|rho'|W + beta rho g ; sup of e,N,r on piece
Le=[abs(e[i+1]-e[i])/H for i in range(24)]
Lr=[];LN=[];sN=[];sr=[]
for i in range(24):
    W0=1-beta*G[i]; rm=max(rho[i],rho[i+1]); gm=max(e[i]-nd[i],e[i+1]-nd[i+1])
    Lr.append(abs(rho[i+1]-rho[i])/H*W0+beta*rm*gm); Nm=F(up(beta*P[i])); LN.append(beta*rm*Nm); sN.append(Nm); sr.append(rm*W0)
worst={}
fl=lambda L: np.array([float(x)*(1+1e-12) for x in L])
Le,Lr,LN,sN,sr=map(fl,(Le,Lr,LN,sN,sr)); sa=fl([nd[i+1] for i in range(24)]); se=fl([max(e[i],e[i+1]) for i in range(24)])
M=S+1; hh=float(h)/2*(1+1e-12)
best={'A':(0,),'B':(0,)}
for i in range(24):
    I=slice(i*M,(i+1)*M)
    for k in range(24):
        K=slice(k*M,(k+1)*M)
        A=np.outer(E[I],N[K])+np.outer(N[I],r[K]); corrA=hh*((Le[i]*sN[k]+LN[i]*sr[k])+(LN[k]*se[i]+sN[i]*Lr[k]))
        B=np.outer(a[I]+r[I],N[K])+np.outer(N[I],a[K]+r[K])
        corrB=hh*((1+Lr[i])*sN[k]+LN[i]*(sa[k]+sr[k])+LN[k]*(sa[i]+sr[i])+sN[i]*(1+Lr[k]))
        for nm,Z,c in (('A',A,corrA),('B',B,corrB)):
            m=Z.max(); 
            if m+c>best[nm][0]:
                p=np.unravel_index(Z.argmax(),Z.shape); best[nm]=(m+c+1e-12,m,a[I][p[0]],a[K][p[1]])
            worst[nm]=max(worst.get(nm,0),m)
for nm in 'AB': print(nm,'rigorous sup <=',best[nm][0],'  max over grid points',worst[nm],' near (a,b)=',best[nm][2:])
print('BOTH < 1:',best['A'][0]<1 and best['B'][0]<1)
