# Explicit Maker plan in the "excess model" of transfer/obstacle.tex.  Types: B bulk, I,J small, R^I_t, R^J_t (t=1..L).
# 1) every r in R_t gets level p_t on B.  2) every i in I gets level t0 on B.  3) i plays R^I_t in the order of decreasing p_t, th=1.  Same for J.
import numpy as np,sys
def run(beta,t0,x,mI,mR,L=12,h=2e-3,pmaxcut=.02,verbose=False,th=1.0):
    K=3+2*L;m=np.zeros(K);m[1]=m[2]=mI;m[3:]=mR/L;m[0]=1-m[1:].sum()
    d=np.zeros((K,K));W=np.ones((K,K));F=np.ones((K,K));smax=0;ok=True
    def play(i,j,amount):   # raise level of i by amount using partners j
        nonlocal smax,ok
        done=0
        while done<amount-1e-12:
            dt=min(h,amount-done);dd=dt/m[j]
            TF=lambda a,b:(m*d[a]*F[:,b])[W[:,b]>1e-6].sum()
            S=TF(i,j)+TF(j,i)
            smax=max(smax,S)
            if S>1+1e-9 or W[i,j]<=1e-6: ok=False;return False
            G=np.zeros((K,K))
            for A,Bb in((j,i),(i,j)):
                f=beta*th*m[Bb]*d[Bb]*F[A]*dd*(W[A]>1e-6);G[A]+=f;G[:,A]+=f   # diagonal gets both
            fr=beta*(1-th*S)*dd
            W[:]=np.maximum(0,W-G);w0=W[i,j];c=min(w0,fr);r=1-c/w0 if w0>1e-9 else 0
            W[i,j]=W[j,i]=w0-c;F[i,j]*=r;F[j,i]=F[i,j]
            d[i,j]+=dd;d[j,i]=d[i,j];done+=dt
        return True
    pm=1-np.sqrt(1-2*m[0]/beta) if 2*m[0]/beta<1 else 1.
    ts=t0+(np.arange(L)+.5)*(x-t0)/L;p=np.minimum(pm-pmaxcut,1-ts-1e-3-(x-t0)/L)
    for s in(0,1):
        for k in range(L): play(3+s*L+k,0,p[k])
    if t0>0:
        for a in(1,2): play(a,0,t0)
    TW=lambda a,b:(m*d[a]*W[:,b]).sum()
    for k in range(L):
        for a in(1,2):
            if not play(a,3+(a-1)*L+k,(x-t0)/L): break
        if not ok: break
    U=(m*W).sum(1)
    if verbose: print('p',p.round(3),'W_IR',W[1,3:3+L].round(3),'W_JRI',W[2,3:3+L].round(3))
    return dict(ok=ok,Smax=round(smax,4),S_IJ=round(TW(1,2)+TW(2,1),4),W_IJ=round(W[1,2],3),W_IB=round(W[1,0],3),xI=round((m*d[1]).sum(),3),UI=round(U[1],3),UR=round(U[3],3))
if __name__=='__main__':
    for beta in(2.02,2.05,2.1,2.15):
        for t0 in(.1,.15,.2,.25,.3):
            for x in(.6,.7,.8):
                r=run(beta,t0,x,.002,.05)
                if r['ok'] or r['S_IJ']>1: print(beta,t0,x,r)
