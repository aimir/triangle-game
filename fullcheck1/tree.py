# own walk of the quadtree; own evaluation of the skipping rules and of Y; writes boxes for myv
import sys,math
tok=open(sys.argv[1]).read().split(); pos=0
def nx():
    global pos; pos+=1; return tok[pos-1]
nk=int(nx()); kn=[(0.,0.)]+[(float(nx()),float(nx())) for _ in range(nk)]
assert kn==[(0,0),(.01,.0036),(.05,.0235),(.1,.05),(.15,.07),(.2,.085)],kn
def eta(e):
    for (a,b),(c,d) in zip(kn,kn[1:]):
        if e<=c: return b+(d-b)*(e-a)/(c-a)
    return kn[-1][1]
def Ieta(t): # trapezoid exact on knots
    s=0
    for (a,b),(c,d) in zip(kn,kn[1:]):
        if t<=a: return s
        u=min(t,c); s+=(b+eta(u))/2*(u-a)
    return s+max(0,t-kn[-1][0])*kn[-1][1]
def Phi(d):
    lo,hi=0,10
    for _ in range(70):
        x=(lo+hi)/2
        if 4*Ieta(x/2)<=d*d: lo=x
        else: hi=x
    return hi
stat={'a<b':0,'triv':0,'axis':0,'phi':0,'cert':0}; area={k:0 for k in stat}; out=[]
def maxq(e,s,lo,hi,w,isb):
    # max of e x+s x^2/2 + w*eta(x or 1-x)
    pts=[lo,hi]+[ (k if isb else 1-k) for k,_ in kn[1:] if lo<(k if isb else 1-k)<hi]; pts.sort()
    f=lambda x:e*x+s*x*x/2+(eta(x if isb else 1-x) if w else 0)
    best=max(map(f,pts))
    for u,v in zip(pts,pts[1:]):
        if s<0 and v>u:
            slope=(f(v)-f(u)-s*(v*v-u*u)/2)/(v-u); t=-slope/s
            if u<t<v: best=max(best,f(t))
    return best
def walk(a,b,w):
    A,B=a+w,b+w
    def c(k): stat[k]+=1; area[k]+=w*w
    if b>=A: return c('a<b')
    e2=max(B,1-a)
    if 1-A-B>eta(min(e2,1))+1e-12: return c('triv')
    if e2<=1/256: return c('axis')
    if Phi(1-a)+Phi(1-b)<1-eta(min(e2,1))-1e-12: return c('phi')
    t=nx()
    if t=='S':
        h=w/2
        for i in (0,1):
            for j in (0,1): walk(a+i*h,b+j*h,h)
        return
    assert t=='C'; r1=nx(); full=nx(); m=int(nx()); ph=[nx() for _ in range(m-1)]; y=[nx() for _ in range(2*(3+3*m))]
    assert 0<float(r1)<=.085; P=[1]+list(map(float,ph))+[0]; assert all(p>q for p,q in zip(P,P[1:]))
    yf=list(map(float,y)); ya=yf[:3+3*m]; yb=yf[3+3*m:]
    Y=max(maxq(ya[0],ya[1],a,A,0,0)+maxq(yb[0],yb[1],b,B,1,1), maxq(ya[0],ya[1],a,A,1,0)+maxq(yb[0],yb[1],b,B,0,1))
    out.append(' '.join([repr(a),repr(A),repr(b),repr(B),repr(Y),r1,full,str(m)]+ph+y)); c('cert')
walk(0.,0.,1.); assert nx()=='E' and pos==len(tok)
open(sys.argv[2],'w').write(f'{nk} '+' '.join(f'{a!r} {b!r}' for a,b in kn[1:])+f'\n{len(out)}\n'+'\n'.join(out)+'\n')
print(stat,area,sum(area.values()))
