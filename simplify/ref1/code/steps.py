# numerical check of the pointwise claims of the appendix (Steps 2-5), Lemma few, Lemma pay (ii)/(iii), Lemma cor numbers
import numpy as np
rng=np.random.default_rng(1); T=np.loadtxt('../table.txt'); n=400000
def L(g): return np.where(g>0,-g*np.log(np.where(g>0,g,1)),0)
w2=w4=wmon=wc=-9
for r in T:
  for o in (1,8):
    K,om,al,a1,ga,l,z=r[o:o+7]; oth=r[(8 if o==1 else 1):][:7]; gb=oth[4]; s=al-om-l/6**.5; ka=K-al
    g=rng.random(n)**rng.choice([.2,1,3],n); g=np.where(rng.random(n)<.1,1-10**(-6*rng.random(n)),g); t=rng.random(n)
    m=rng.random(n)<.3; t=np.where(m,1-10**(-5*rng.random(n)),t); h=t*(1-t)/2; rho=h+(1-h)*rng.random(n)**2; rho=np.where(rng.random(n)<.3,h*(1+1e-3*rng.random(n)),rho); rho=np.minimum(rho,1)
    V=rng.exponential(1,n)*(rng.random(n)<.8); N=lambda g:1-g-ga*L(g)
    br=ka*t*(1-t)-N(g)+2*a1*(1-g)*np.maximum(1-t-rho,0)-2*s*np.maximum(rho-1+t,0); val=(br-gb*V)/(2*rho)
    Q=N(g)+gb*V; A=np.where(Q<=ka,ka/2-np.sqrt(np.maximum(ka*Q,0)),-Q/2); B=ka-(4-5*a1)*(1-g)+4*ga*L(g)-4*gb*V
    w4=max(w4,(val-np.maximum(A,B)).max())
    # type A closed form versus fine t grid
    tt=np.linspace(0,1,4001)[:-1]; q=Q[:200,None]; w5=(ka*tt/2-q/(2*(1-tt))).max(1); assert (w5<=A[:200]+1e-12).all() and (A[:200]-w5<1e-3).all()
    # step 2: C>=0, d=C-(1-t-rho)>=0
    C=np.maximum(1-t-rho,0)+rng.exponential(.3,n); d=C-(1-t-rho); w2=max(w2,(2*a1*(1-g)*(C-np.maximum(1-t-rho,0))+2*s*np.maximum(rho-1+t,0)-2*s*d).max())
    # bracket nondecreasing in g for general (t,rho)
    g2=np.minimum(1,g+(1-g)*rng.random(n)); br2=ka*t*(1-t)-N(g2)+2*a1*(1-g2)*np.maximum(1-t-rho,0)-2*s*np.maximum(rho-1+t,0); wmon=max(wmon,(br-br2).max())
    x=rng.random(n); y=rng.random(n); P=lambda x:x-al*(2*x-x*x)+l*(2*x-x*x/6**.5)-ka*(x*x/2-x**3/3); wc=max(wc,(P((x+y)/2)-(P(x)+P(y))/2).max())
print('max over all rows (should be <=~1e-12): step2 %.2e  step4 %.2e  monotone in g %.2e  convexity %.2e'%(w2,w4,wmon,wc))
# Lemma pay constants
k=(1-9**-4)/(4*np.log(9)); print('25/(8 kappa)=%.4f (<28)'%(25/(8*k)))
m=np.linspace(1e-6,1,1001); print('max 2ln(5(1-m/10)/(1-m/2))/(2ln9)=%.6f'%((2*np.log(5*(1-m/10)/(1-m/2))).max()/(2*np.log(9))))
th=np.linspace(1e-9,2*np.log(9),100001); print('min(1-e^{-2th}-2k th)=%.2e'%((1-np.exp(-2*th)-2*k*th).min()))
# optimal trimming fraction and resulting constant
e=np.linspace(.005,.3,2000); V=2*np.log((1-e)/e); kk=(1-np.exp(-2*V))/(2*V); c=2/(kk*(1-2*e)**2); print('best constant with other trimming: %.3f at fraction %.4f'%(c.min(),e[c.argmin()]))
# Lemma cor numbers
w=np.linspace(1e-9,.01,1500)[:,None]; y=np.linspace(0,.01,1500)[None,:]
R=np.sqrt(14*y+2/(1-2*y/3)); h=lambda x:x*(1-x)/2; g=w+y-(y*y+w*w)/2-w*R; ok=y>=w; print('case y>=w small: R max %.5f, min (bound-h(y))/y %.4f, h(x)<=h(y): %s'%(R.max(),((g-h(y))/np.where(y>0,y,1))[ok&(y>0)].min(),bool((np.broadcast_to(h(w)-h(y),ok.shape)[ok]<=1e-15).all())))
ok=(y>=w/2)&(y<=w); g2=w-(y*y+w*w)/2-w*np.sqrt(14*y); print('case w/2<=y<=w: min bound/w %.4f, min (bound-max h)/w %.4f'%((g2/w)[ok].min(),((g2-np.maximum(h(w),h(y)))/w)[ok].min()))
y=np.linspace(1e-6,.9,3000)[None,:]; w=np.linspace(0,1,1500)[:,None]*y/10; R=np.sqrt(14*y+2/(1-2*y/3)); g=w+y-(y*y+w*w)/2-w*R; print('case w<=y/10: R max %.4f, min (bound-h(y))/y %.4f, min(bound-h(y)-w/50)/y %.4f, max h(x)-h(y) %.2e'%(R.max(),((g-h(y))/y).min(),((g-h(y)-w/50)/y).min(),(h(w)-h(y)).max()))
