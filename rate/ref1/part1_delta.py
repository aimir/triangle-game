"""Part I: does the proof give delta=min(1e-5, zeta^2/2, zeta/50)?  (i) the elementary inequalities in the corner lemma,
(ii) part (b) of the computer proposition with the printed table, own bisection with Lipschitz bounds (floating point, safety 1e-9)."""
import re, numpy as np
T=[]
for l in open('../sqrt2_rate.tex'):
    if re.match(r'^\d+\.\d+&',l.strip()): T.append([float(x) for x in l.strip().rstrip('\\').split('&')])
print(len(T),'lines of the table')
s6=6**.5
h=lambda x:.5*x*(1-x)
def Phi(p,x):
    K,om,al,a1,ga,l,z=p; return x-al*(2*x-x*x)+l*(2*x-x*x/s6)-(K-al)*(x*x/2-x**3/3)
# conditions (cond) and convexity
for t in T:
    for p in (t[1:8],t[8:15]):
        K,om,al,a1,ga,l,z=p; s=al-om-l/s6
        assert K>=al-1e-12 and s>=a1-1e-9 and a1>0 and s>=.5*(K-al)-1e-9 and ga+2*a1<=1+1e-9 and l+om*z>0,(t[0],s,a1,.5*(K-al))
print('condition on the multipliers ok')
def corner(x,y):
    w=1-x; return (w<=.01 and y<=.01) or (y<=.9 and w<=y/10)
# (ii) squares: maxima over a square from the corners, since each bound is convex in (x,y) and h is Lipschitz 1/2
def sq_ok(x0,x1,y0,y1):
    if y0>x1: return True
    # corner lemma on the whole square
    if (1-x0<=.01 and y1<=.01) or (y1<=.9 and 1-x0<=y0/10): return True
    H=1e-5+1e-9+max(h(np.clip(.5,x0,x1)),h(np.clip(.5,y0,y1)))
    if x1+y1<=1-H: return True
    if s6*(2-x0-y0)<=1-H: return True
    c=[(x0,y0),(x0,y1),(x1,y0),(x1,y1)]
    for t in T:
        if max(Phi(t[1:8],a) for a in(x0,x1))+max(Phi(t[8:15],b) for b in (y0,y1))+t[0]<=1-H: return True
    return False
st=[(0.,1.,0.,1.)]; cnt=0; bad=0; mind=1
while st:
    x0,x1,y0,y1=st.pop(); cnt+=1
    if sq_ok(x0,x1,y0,y1): continue
    d=(x1-x0)/2; mind=min(mind,d)
    if d<1e-7: bad+=1; print('open square near',x0,y0); 
    if d<1e-7:
        if bad>5: break
        continue
    xm,ym=(x0+x1)/2,(y0+y1)/2
    st+=[(x0,xm,y0,ym),(xm,x1,y0,ym),(x0,xm,ym,y1),(xm,x1,ym,y1)]
print('part (b): squares',cnt,'smallest side',mind,'failures',bad)
# (i) corner lemma, the last two steps
y=np.linspace(1e-6,.01,4001)
R=lambda y:np.sqrt(14*y+2/(1-2*y/3))
print('R(.01)=%.5f R(.9)=%.5f'%(R(.01),R(.9)))
print('case w<=y<=.01: min gain/w', min(((yy/2-w*(R(yy)-1+w/2))/w) for yy in y[::40] for w in np.linspace(yy/1000,yy,60)))
print('case w<=y/10  : min gain/w', min(((yy/2-w*(R(yy)-1+w/2))/w) for yy in np.linspace(1e-6,.9,2000) for w in np.linspace(yy/1000,yy/10,30)))
print('case w/2<=y<=w: min (1-S-h)/w >=', 1-.01-.14**.5-.5)
