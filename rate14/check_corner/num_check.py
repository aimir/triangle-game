# numerical checks for corner.tex / fast.tex (one core, short)
import math, random
import numpy as np
random.seed(1); rng=np.random.default_rng(1)
e=math.e
# 1. final case distinction: worst case mu/max(w,y) from (concl),(gain), exact inputs of the text, eta = 1e-4
eta=1e-4; w0=eta**2; eps=1e-4; e1=1e-5
worst={}
def lower(w,y):
    # smallest value that the text's inequalities allow (loss) + (gain), incl. I<=y
    if y<w/4:
        S=1-w+y; return 'y<w/4',(1-S)-max(.5*w*(1-w),.5*y*(1-y))
    I=min(y, math.sqrt(2.01*w*w/(1-y)) if y<1 else y)
    oneS=w+y-(y*y+w*w)/2-6e-4*y-I
    c='1' if (y<=eta and y<=w) else '2' if y<=eta else '3' if y<=.9 else '4'
    return c,oneS-max(.5*w*(1-w),.5*y*(1-y))
for lw in np.linspace(-14,math.log10(w0),500):
    w=10**lw
    ys=np.concatenate([10**np.linspace(lw-3,0,1500),np.linspace(.85,1-w,300),w*np.linspace(.2,3,300)])
    for y in ys:
        if y>1-w: continue
        c,m=lower(w,y); r=m/max(w,y)
        if r<worst.get(c,(9,))[0]: worst[c]=(r,w,y)
print('case distinction, min mu/max(w,y):',worst)
# 2. loss constant: (1/(1+eps))*(y-(y^2+w^2)/2 -4e-4 y) >= y-(y^2+w^2)/2-6e-4 y
print('loss const ok:',all((1/(1+eps))*(y-(y*y+w*w)/2-4e-4*y)>=y-(y*y+w*w)/2-6e-4*y for w in [0,1e-9,1e-8] for y in np.linspace(1e-9,1,2001) if y>=w/4))
# 3. gain constant
print('gain factor',2*(1+2*1e-5)/((1-eps)),'<=2.001')
# 4. (c2)
def c2(m):
    mp=(1-2*eps)*m; return 2*(1+eps)/(1-2*eps)*math.log(5*(1-mp/10)/(1-mp/2))
print('c2 max',max(c2(m) for m in np.linspace(1e-6,1+eps,2001)))
# 5. number of blocks with s>=c5 sqrt y, against 50 ln(e/y)
c5=1e-7
print('blocks/ln(e/y) max',max(2*max(0,math.floor(math.log2(1/(c5*math.sqrt(y)))))/math.log(e/y) for y in 10**np.linspace(-40,0,4000)))
# 6. sqrt(y) ln(e/y) <= 2 ; increasing below 1/e
g=[math.sqrt(y)*math.log(e/y) for y in 10**np.linspace(-12,0,5000)]
print('max sqrt(y)ln(e/y)',max(g))
# 7. C3, C5, early plays
print('C3 need',2*(2*(1+eps)+21)+1,' sqrt8*50',50*math.sqrt(8),' C5 need',(1+eps)*1.25*math.sqrt(480),' 143c5+c5^2',143*c5+c5*c5)
# 8. eta really exists: C6 = 3042
C6=142+100*29
et=1e-4
while 4*C6*math.sqrt(et)*math.log(e/et)>1e-4 or 2*C6*et>1e-4: et/=2
print('C6',C6,'admissible eta',et,'w0',et**2)
# 9. dyadic lemma
bad=0;mx=0
for t in range(1,150):
    for s in range(0,t):
        W=[]
        for p in range(0,9):
            r=-(-s//2**p)
            while (r+2)*2**p<=t: W.append((r*2**p,p)); r+=1
        M=[(a,p) for (a,p) in W if not any(q>p and b<=a and a+2**p<=b+2**q for (b,q) in W)]
        cov=sorted(x for (a,p) in M for x in range(a,a+2**p))
        if cov!=list(range(s,max(s,t-1))): bad+=1
        cnt={}
        for a,p in M: cnt[p]=cnt.get(p,0)+1
        mx=max(mx,max(cnt.values(),default=0))
print('dyadic: violations',bad,'max windows per length',mx)
# 10. cups, one emptied (fast Lemma cup), greedy adversaries
def cups(n,rounds,mode):
    a=np.zeros(n); P=1.; best=0
    alive=n
    for r in range(rounds):
        if mode==0: a+=rng.dirichlet(np.ones(n))*P
        elif mode==1:
            k=max(1,n-r%n); idx=np.argsort(-a)[:k]; a[idx]+=P/k
        else:
            m=a.max(); idx=np.where(a>=m-1e-9)[0]; a[idx]+=P/len(idx)
        best=max(best,a.max()); a[a.argmax()]=0
    return best
for n in (10,100,1000): print('cup n',n,[round(cups(n,4*n,m),2) for m in (0,1,2)],'bound',round(math.log(n)+2,2))
