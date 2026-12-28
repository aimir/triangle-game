# One play A x A from the empty board (A of mass m, R = rest untouched), model P. State x (level of A), f=F_AA, h=F_AR.
# Exact star danger of a clone of A by Lemma 1 / Prop. 2 (necessary condition, pointwise in the loads (x+a,t) on (A,R)):
#  when (x+a)h+t reaches 1 the leaf set R must be closed; then U(X) must be <= m rho_A phi_A with phi_A <= min(f,(1-(x+a)f-th)/x).
# D = max over a of U(X)-m rho_A phi_A ; the empty board has D = -(beta-2)/2 ; D>0: a tiny star wins.
# usage: python3 oneplay.py beta m  -> for each rule the largest D during the play
import sys,numpy as np
be=float(sys.argv[1]);m=float(sys.argv[2]);N=int(sys.argv[3]) if len(sys.argv)>3 else 4000
def D(x,f,h):
    d=x/m;r=max(0,1-be*x*d)
    fo=f if r>0 else 0.
    a=np.linspace(0,1.2,1201) if fo>0 else np.zeros(1)
    if h<=1e-12: return -9.
    t=np.maximum(0,(1-(x+a)*h));ra=r-be*a*d;
    ok=(ra>0)|(a==0)
    U=m*fo*r+(1-m)*h-be*(a+t-.5*((x+a)**2*fo+2*(x+a)*t*h+t*t-x*x*fo))
    SA=(x+a)*fo+t*h
    cap=np.minimum(fo,np.maximum(0,(1-SA)/max(x,1e-12)))
    # A can be played only while it is open with S_aA<=1
    v=np.where(ok&((x+a)*fo<=1),U-m*np.maximum(ra,0)*cap,-9)
    return float(v.max())
def run(rule,X):
    x=0;f=h=1.;dx=X/N;mx=-9;arg=0;tr=[]
    for n in range(N):
        d=x/m;r=1-be*x*d
        if f<=0 or r<=0: break
        B=be*(1-2*x*f)*dx   # claims per vertex of A, times 2
        x2=x+dx;r2=max(1-be*x2*x2/m,1e-9)
        def to(s): return max(0.,f-s*B/(m*r2)),max(0.,h-(1-s)*B/(2*(1-m)))
        if rule=='pair': s=1.
        elif rule=='rest': s=0.
        elif rule=='greedy': s=min([0.,.25,.5,.75,1.],key=lambda s:(D(x2,*to(s)),-s))
        else: s=float(rule)
        f,h=to(s);x=x2;v=D(x,f,h);tr.append((x,f,h,v,s))
        if v>mx: mx=v;arg=n
    return mx,tr[arg],tr[-1]
if __name__=='__main__':
    print('beta',be,'m',m,'empty board',round(D(0,1.,1.),4))
    for rule in ['pair','greedy','rest','.5']:
        a=run(rule,1.0);print(rule,'max D %.4f'%a[0],'at x f h D s',*['%.3f'%z for z in a[1]],' end',*['%.3f'%z for z in a[2]])
