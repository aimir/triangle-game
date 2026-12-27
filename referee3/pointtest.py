# Referee: pointwise test of accepted block pairs against (C1)-(C3) exactly as printed in the paper (G, J_D, not Lambda/theta/kappa),
# at the corners and at random points of the blocks, with one-sided derivatives in every closed cell that contains the point.
import numpy as np, sys
tok=open(sys.argv[1]).read().split();I,J=int(tok[0]),int(tok[1]);v=np.array(tok[2:],float)
a=v[:I+1];z=v[I+1:I+J+2];p=v[I+J+2:2*I+J+3];L=v[2*I+J+3:].reshape(I+1,J+1)
P=np.r_[0,np.cumsum((p[1:]+p[:-1])/2*np.diff(a))]
D=np.loadtxt(sys.argv[2],ndmin=2);rng=np.random.default_rng(5)
def GD(c,r,A,Z): # polynomial of cell (c,r) and its partial derivatives at (A,Z)
    ha=a[c+1]-a[c];hz=z[r+1]-z[r];u=(A-a[c])/ha;w=(Z-z[r])/hz
    l=L[c,r]*(1-u)*(1-w)+L[c+1,r]*u*(1-w)+L[c,r+1]*(1-u)*w+L[c+1,r+1]*u*w
    la=((L[c+1,r]-L[c,r])*(1-w)+(L[c+1,r+1]-L[c,r+1])*w)/ha;lz=((L[c,r+1]-L[c,r])*(1-u)+(L[c+1,r+1]-L[c+1,r])*u)/hz
    return (1-A)**2/2-l,-(1-A)-la,-lz
def side(i,j,u,w):
    A=a[i]+u*(a[i+1]-a[i]);A=np.where(u==1,a[i+1],A);Z=z[j]+w*(z[j+1]-z[j]);Z=np.where(w==1,z[j+1],Z);pp=p[i]+u*(p[i+1]-p[i]);N=np.exp(-(P[i]+(A-a[i])*(p[i]+pp)/2))
    cells=[]
    for dc in(-1,0,1):
        for dr in(-1,0,1):
            c,r=i+dc,j+dr;on=(c>=0)&(c<I)&(r>=0)&(r<J)&((dc>=0)|(u==0))&((dc<=0)|(u==1))&((dr>=0)|(w==0))&((dr<=0)|(w==1))
            c=np.clip(c,0,I-1);r=np.clip(r,0,J-1);cells.append((on,)+GD(c,r,A,Z)[1:])
    return A,Z,pp,Z*N,GD(i,j,A,Z)[0],cells
i,j,k,l=[D[:,c].astype(int) for c in (0,1,6,7)];h,hh=D[:,12],D[:,13];worst=np.inf;n=0
def pick(lo,hi,m):return lo if m==0 else hi if m==1 else lo+(hi-lo)*rng.random(len(lo))
modes=[(m>>0&1,m>>1&1,m>>2&1,m>>3&1) for m in range(16)]+[(2,)*4]*30+[(rng.integers(3),rng.integers(3),rng.integers(3),rng.integers(3)) for _ in range(20)]
for m in modes:
    A,Z,pa,nu,G,C=side(i,j,pick(D[:,2],D[:,3],m[0]),pick(D[:,4],D[:,5],m[1]));B,Y,pb,mu,H,E=side(k,l,pick(D[:,8],D[:,9],m[2]),pick(D[:,10],D[:,11],m[3]))
    inS=(G>0)&(H>0);n+=inS.sum()
    def chk(s,mask):
        global worst
        q=s[mask&inS]
        if len(q):worst=min(worst,q.min())
    with np.errstate(all='ignore'):
        chk(1-(mu*A+nu*B+h+hh),inS);chk(h-pa*G*mu,Z==1);chk(hh-pb*H*nu,Y==1)
        for on,ga,gz in C:chk(1+(-mu*A+mu*ga+Z*gz*(pa*mu-h/G))-hh,on)
        for on,ga,gz in E:chk(1+(-nu*B+nu*ga+Y*gz*(pb*nu-hh/H))-h,on)
print('accepted block pairs',len(D),'point pairs in SxS',n,'smallest pointwise slack %.3e'%worst,'(must be > 0)')
