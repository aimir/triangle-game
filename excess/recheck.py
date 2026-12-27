# Independent re-check of the schedule in attack3.py, written from the definition of the excess model in transfer/obstacle.tex only.
# State d, W, F.  one=True: ONE number th in [0,1] per play, as the model is written.  one=False: for each neighbour type k separately Maker
# has either the typical number of threats (computed with W) or the largest possible one (computed with F); this contains the exact model.
#   S^F = sum_k m_k d_ik F_kj + sum_k m_k d_jk F_ki   (pairs with W<=WMIN count as closed);  need th*S^F <= 1
#   forced: W_ik -= beta th m_j d_jk F_ik dd (all k), W_jk -= beta th m_i d_ik F_jk dd;  free: beta (1-th S^F) dd on W_ij;  F_ij shrinks by the free claims only.
# Midpoint (second order) steps.  A play stops if any W it needs would become negative.
import numpy as np,sys
WMIN=1e-4
class M:
    def __init__(s,b,m): s.b=b;s.m=np.array(m,float);K=len(m);s.d=np.zeros((K,K));s.W=np.ones((K,K));s.F=np.ones((K,K));s.neg=0.;s.maxS=0;s.typ=0.
    def SF(s,i,j,d,F,W):
        G=np.where(W<=s.typ,W,F) if s.typ>0 else np.where(W>1e-12,F,0.);return (s.m*d[i]*G[:,j]).sum()+(s.m*d[j]*G[:,i]).sum(),G
    def rate(s,i,j,th,d,F,W):
        S,G=s.SF(i,j,d,F,W);t=min(1.,1/S) if th is None and S>0 else (1. if th is None else th)
        H=np.zeros_like(W);a=s.b*t*s.m[j]*d[j]*G[i];H[i]+=a;H[:,i]+=a;c=s.b*t*s.m[i]*d[i]*G[j]
        H[j]+=c;H[:,j]+=c
        if i==j: H=H/1.
        return H,s.b*(1-t*S),t*S
    def play(s,i,j,lv,th):
        dd=lv/s.m[j];H,fr,S=s.rate(i,j,th,s.d,s.F,s.W);d=s.d.copy();d[i,j]+=dd/2;d[j,i]=d[i,j]
        W=s.W-H*dd/2;w=W[i,j]-fr*dd/2
        if w<=0: return False
        F=s.F.copy();F[i,j]*=w/W[i,j];F[j,i]=F[i,j];W[i,j]=W[j,i]=w
        H,fr,S=s.rate(i,j,th,d,F,W);Wn=s.W-H*dd;s.neg=min(s.neg,Wn.min());Wn=np.maximum(Wn,0.);w=Wn[i,j]-fr*dd
        if w<=1e-9: return False
        s.F[i,j]*=w/Wn[i,j];s.F[j,i]=s.F[i,j];Wn[i,j]=Wn[j,i]=w;s.W=Wn;s.d[i,j]+=dd;s.d[j,i]=s.d[i,j];s.maxS=max(s.maxS,S);return True
def run(b,x,mI0,mJ0,pI,pJ,L,h,keep=2e-3,mk=.002,mi=1e-5,one=False):
    m=[0,mi,mi]+[mI0]+[mk/L]*L+[mJ0]+[mk/L]*L;m[0]=1-sum(m);s=M(b,m);s.typ=0. if one else keep;B=(3,4+L);P=(pI,pJ);sch=[]
    for base,p in zip(B,P):
        t0=1-p;lev=[p]+[min(p,1.001-(t0+k*(x-t0)/L)) for k in range(L)];cur=[0.]*(L+1);sch.append((t0,lev))
        while any(c<l-1e-12 for c,l in zip(cur,lev)):
            for a in range(L+1):
                if cur[a]<lev[a]-1e-12:
                    q=min(h,lev[a]-cur[a]);blk=s.W[base:base+L+1,base:base+L+1].min()
                    if not s.play(base+a,0,q,None if (blk>keep or not one) else 0.): return 'host type %d stops at level %.3f of %.3f'%(a,cur[a],lev[a])
                    cur[a]+=q
    s.typ=0.;ok=[]
    for a,base,(t0,lev) in zip((1,2),B,sch):
        good=True
        for k,l in [(0,t0)]+[(k+1,(x-t0)/L) for k in range(L)]:
            nn=int(np.ceil(l/h))
            for _ in range(nn):
                if not s.play(a,base+k,l/nn,None): good=False;break
            if not good: break
        ok.append(good)
    T=lambda i,j:(s.m*s.d[i]*s.W[:,j]).sum()
    return 'done %s x %.3f %.3f  T_I(J) %.4f T_J(I) %.4f  S %.4f  W_IJ %.3f  most negative W before clipping %.1e  max th*S %.4f'%(ok,(s.m*s.d[1]).sum(),(s.m*s.d[2]).sum(),T(1,2),T(2,1),T(1,2)+T(2,1),s.W[1,2],s.neg,s.maxS)
if __name__=='__main__':
    a=list(map(float,sys.argv[1:]));print(a,run(*a[:6],int(a[6]),a[7],one=len(a)>10,keep=a[8] if len(a)>8 else 2e-3,mi=a[9] if len(a)>9 else 1e-5),flush=True)
