"""Independent second check of table.txt for the criterion of twostate.tex (numpy, breadth-first subdivision).
usage: verify.py table.txt [maxdepth [part parts]] (split into parts to keep each run short). Prints the number of block pairs that remain undecided (must be 0)."""
import sys, time
import numpy as np
from fractions import Fraction
t0=time.time();tok=open(sys.argv[1]).read().split();depth=int(sys.argv[2]) if len(sys.argv)>2 else 9
I,J=int(tok[0]),int(tok[1]);it=iter(tok[2:]);R=lambda n:[next(it) for _ in range(n)]
a_,z_,p_,L_=R(I+1),R(J+1),R(I+1),R((I+1)*(J+1));assert next(it,None) is None
a,z,p=[np.array(x,float) for x in (a_,z_,p_)];L=np.array(L_,float).reshape(I+1,J+1)
F=Fraction;assert F(a_[0])==0 and F(z_[0])==0 and F(z_[-1])==1 and F(a_[-1])<1 and all(F(x)>=0 for x in p_)
assert all(F(a_[i])<F(a_[i+1]) for i in range(I)) and all(F(z_[j])<F(z_[j+1]) for j in range(J))
assert all((1-F(a_[-1]))**2/2<=F(x) for x in L_[-J-1:])                       # G(X,.)<=0
assert all(F(L_[i*(J+1)+j])<=F(L_[i*(J+1)+j+1]) for i in range(I+1) for j in range(J)) # Lambda increasing in z
beta0=1/(F(1,2)-F(L_[J]));print("beta0 =",beta0,"=",float(beta0),"sqrt",float(beta0)**.5)
up=lambda x:x+1e-12*(1+np.abs(x));dn=lambda x:x-1e-12*(1+np.abs(x));MARG=1e-8
q=np.r_[0,np.cumsum((p[1:]+p[:-1])/2*np.diff(a))];sA=np.diff(L,axis=0)/np.diff(a)[:,None];sZ=np.diff(L,axis=1)/np.diff(z)[None,:]
# sA[c,j]: slope in a of column cell c at node z_j; sZ[i,r]: slope in z of row cell r at node a_i
class Blocks:
    def __init__(s,i,j,a0,a1,z0,z1):
        s.i,s.j,s.a0,s.a1,s.z0,s.z1=i,j,a0,a1,z0,z1;da=a[i+1]-a[i];dz=z[j+1]-z[j];u0,u1=(a0-a[i])/da,(a1-a[i])/da;w0,w1=(z0-z[j])/dz,(z1-z[j])/dz
        P0,P1=p[i]+u0*(p[i+1]-p[i]),p[i]+u1*(p[i+1]-p[i]);s.nu=up(z1*np.exp(-(q[i]+(a0-a[i])*(p[i]+P0)/2)));pm=up(np.maximum(P0,P1))
        c=[(1-u)*(1-w)*L[i,j]+u*(1-w)*L[i+1,j]+(1-u)*w*L[i,j+1]+u*w*L[i+1,j+1] for u in(u0,u1) for w in(w0,w1)];G=up((1-a0)**2/2-np.minimum.reduce(c));s.live=G>0;Gp=np.maximum(G,1e-300)
        s.top=z1>=1;s.need=np.where(s.top,up(pm*Gp),0.);s.th=np.full((len(i),9),0.);s.ka=np.full((len(i),9),1e3);s.on=np.zeros((len(i),9),bool);m=0
        for di in(-1,0,1):
            for dj in(-1,0,1):
                c,r=i+di,j+dj;ok=(c>=0)&(c<I)&(r>=0)&(r<J)&((di>=0)|(a0<=a[i]))&((di<=0)|(a1>=a[i+1]))&((dj>=0)|(z0<=z[j]))&((dj<=0)|(z1>=z[j+1]));c=np.clip(c,0,I-1);r=np.clip(r,0,J-1)
                # slope in a on cell (c,r) at the two extreme z of (block cap cell)
                def SA(w):return sA[c,r]*(1-w)+sA[c,r+1]*w
                def SZ(u):return sZ[c,r]*(1-u)+sZ[c+1,r]*u
                W=[w0,w1] if dj==0 else [np.full(len(i),1. if dj<0 else 0.)]*2;V=[u0,u1] if di==0 else [np.full(len(i),1. if di<0 else 0.)]*2;ZZ=[z0,z1] if dj==0 else [z0,z0] if dj<0 else [z1,z1]
                zx,zn=np.maximum(SZ(V[0]),SZ(V[1])),np.minimum(SZ(V[0]),SZ(V[1]));th=np.maximum(1+SA(W[0])+ZZ[0]*pm*zx,1+SA(W[1])+ZZ[1]*pm*zx)
                s.th[:,m]=np.where(ok,np.maximum(up(th),0),0.);s.ka[:,m]=np.where(ok,np.clip(dn(z0*np.maximum(zn,0)/Gp),0,1e3),1e3);s.on[:,m]=ok;m+=1
    def take(s,k):return Blocks(s.i[k],s.j[k],s.a0[k],s.a1[k],s.z0[k],s.z1[k])
    def split(s):
        am,zm=(s.a0+s.a1)/2,(s.z0+s.z1)/2;f=lambda *x:np.stack(x,1).ravel()
        return Blocks(np.repeat(s.i,4),np.repeat(s.j,4),f(s.a0,am,s.a0,am),f(am,s.a1,am,s.a1),f(s.z0,s.z0,zm,zm),f(zm,zm,s.z1,s.z1))
def decided(B,x,y):
    """True only where constants h,k >= 0 are exhibited and the inequalities (margin MARG) are checked for them (line "good"); the search for h,k is heuristic"""
    nx,ny=B.nu[x],B.nu[y];h0=np.where(B.top[x],B.need[x]*ny+2*MARG,0.);k0=np.where(B.top[y],B.need[y]*nx+2*MARG,0.);R=1-ny*B.a1[x]-nx*B.a1[y];h,k=h0.copy(),k0.copy();out=~(B.live[x]&B.live[y]);act=np.where(~out&(h+k<R-MARG))[0]
    for _ in range(150):
        if not len(act):break
        xa,ya=x[act],y[act];ha,ka=h[act],k[act]
        Ax=1-ny[act][:,None]*B.th[xa]-MARG;Ay=1-nx[act][:,None]*B.th[ya]-MARG;Kx,Ky=B.ka[xa],B.ka[ya]
        good=((ka[:,None]<=Ax+Kx*ha[:,None])&(ha[:,None]<=Ay+Ky*ka[:,None])).all(1)&(ha+ka<R[act]-MARG);out[act[good]]=True
        with np.errstate(divide='ignore',invalid='ignore'):
            h2=np.where(ka[:,None]>Ax+Kx*ha[:,None],(ka[:,None]-Ax)/Kx+1e-8,0).max(1);hb=np.minimum(np.maximum(ha,np.nan_to_num(h2,nan=9.,posinf=9.)),9.);k2=np.where(hb[:,None]>Ay+Ky*ka[:,None],(hb[:,None]-Ay)/Ky+1e-8,0).max(1)
        h[act]=np.maximum(ha,np.nan_to_num(h2,nan=9.,posinf=9.));k[act]=np.maximum(ka,np.nan_to_num(k2,nan=9.,posinf=9.));act=act[~good];act=act[h[act]+k[act]<R[act]-MARG]
    return out
i,j=np.divmod(np.arange(I*J),J);B=Blocks(i,j,a[i],a[i+1],z[j],z[j+1]);x,y=np.triu_indices(I*J);k,K=(int(sys.argv[3]),int(sys.argv[4])) if len(sys.argv)>4 else (0,1);x,y=x[k::K],y[k::K]
def run(B,x,y,d):
    """depth-first over chunks"""
    tot=len(x);rem=0;ch=150000
    for s in range(0,len(x),ch):
        xs,ys=x[s:s+ch],y[s:s+ch];f=~decided(B,xs,ys)
        if not f.any():continue
        if d==depth:rem+=f.sum();continue
        xs,ys=xs[f],ys[f];u=np.unique(np.r_[xs,ys]);C=B.take(u).split();X4=np.searchsorted(u,xs)*4;Y4=np.searchsorted(u,ys)*4
        o=np.arange(4);xx=(X4[:,None,None]+o[None,:,None]+np.zeros((1,1,4),int)).ravel();yy=(Y4[:,None,None]+o[None,None,:]+np.zeros((1,4,1),int)).ravel();t,r=run(C,xx,yy,d+1);tot+=t;rem+=r
    return tot,rem
tot,rem=run(B,x,y,0);print("block pairs examined %d, undecided %d, time %.0fs"%(tot,rem,time.time()-t0));sys.exit(rem>0)
