# certificate tree generator; usage: genall.py out logevery ; resumable by region through env ROOT="a,b,w"
from s6lp import *
import os,subprocess
HEAD='';OLD=[l for l in open('old.txt').read().split('\n') if l] if os.path.exists('old.txt') else []
C9=(.94,.86,.76,.65,.54,.43,.32,.2,.1);C7=(.9,.76,.6,.45,.31,.19,.09);C5=(.86,.67,.45,.25,.1)
KN=[(.01,.0036),(.05,.0235),(.1,.05),(.15,.07),(.2,.085)];E=Eta(KN)
out=open(sys.argv[1],'w');t0=time.time();cnt=[0,0];ES=1/256
LL={}
def getL(c,big):
  if (c,big) not in LL:LL[(c,big)]=LP(E,c,big=big)
  return LL[(c,big)]
def fmt(v):return '%.6g'%v if abs(v)<1000 else '%.8g'%v
def Ieta(t):
  r=0;e=E.e;v=E.v
  for i in range(1,len(e)):
    u=min(t,e[i])
    if u>e[i-1]:r+=(v[i-1]+float(E(u)))/2*(u-e[i-1])
  return r+(v[-1]*(t-e[-1]) if t>e[-1] else 0)
def Phi(d):
  lo,hi=0.,8.
  for i in range(60):
    x=(lo+hi)/2
    if 4*Ieta(x/2)<=d*d:lo=x
    else:hi=x
  return hi
def tryv(L,r1,full,a,b,w):
  ph=L.ph[:-1];y=L.y[1:1+2*L.M].copy()
  for i in range(2*L.M):
    if i%L.M>1:y[i]=max(y[i],0)
  line="C %s %d %d %s %s\n"%(fmt(r1),full,L.m,' '.join('%.6g'%p for p in ph),' '.join('%.9g'%v for v in y))
  open('tmpc.txt','w').write(HEAD+line+"E\n")
  r=subprocess.run(['./s1all_t','tmpc.txt',repr(a),repr(b),repr(w)],capture_output=True,text=True).stdout
  return line if 'VERIFIED' in r and '1 boxes' in r else None
def rec(a,b,w,dep,hint):
  if b>=a+w:return
  e2=min(1.,max(b+w,1-a));e1=max(b,1-a-w)
  if 1-(a+w)-(b+w)>float(E(e2))+1e-7:return
  if e2<=ES:return
  if Phi(1-a)+Phi(1-b)<1-float(E(e2))-1e-6:return
  if OLD:
    l=OLD.pop(0);out.write(l+'\n')
    if l[0]=='C':cnt[0]+=1;return
    cnt[1]+=1;h=w/2
    for i in (0,1):
      for j in (0,1):rec(a+i*h,b+j*h,h,dep+1,None)
    return
  lo=(a,b);hi=(a+w,b+w);h2=hint;nd=float(E(e2));line=None;full=1 if (1-a-w)<.2*(b+w) else 0
  if w<.3 and e1>0 and (e2/max(e1,1e-9)<2.05 or w<.13 and e2>.13):
    d=(1-a-w/2)/max(b+w/2,1-a-w/2);em=(e1+e2)/2;ms=(.1,.2,.3) if e2<.06 else (.03,.07,.15) if e2<.13 else (.03,.06) if e2<.3 else (.015,.03)
    top=E.top;g=hint if hint else min(top,em*(.07+.25*d));big=min(6000,max(1000,20/e1));tried={}
    for cl in ((C5,C7) if e2<.13 else (C7,C9)):
      L=getL(cl,big);fs=(1.,1.6,.6,2.4) if not tried else (1.,)
      if tried:g=min(tried,key=tried.get)
      for f in fs:
        r1=float('%.4g'%min(top,g*f))
        if (r1 in tried and fs!=(1.,)):continue
        y0=None
        for mm in ms:
          v=L.solve(lo,hi,r1,tmax=40,tol=.01*nd,stop=(1-mm*nd,1.-mm*nd*.5),y0=y0,full=full)
          if v is None:break
          tried[r1]=min(L.lb,tried.get(r1,9))
          if .2<v<1-mm*nd:
            line=tryv(L,r1,full,a,b,w);y0=L.y
            if line:break
          else:break
        if line or min(tried.values(),default=9)>1+.3*nd:break
      if line or min(tried.values(),default=9)>1+.04*nd:break
    if tried:h2=min(tried,key=tried.get)
  if line:
    out.write(line);out.flush();cnt[0]+=1
    print(cnt,"dep",dep,lo,"w",w,"r1",r1,"m",L.m,"slack/need %.3f"%((1-L.best)/nd),"it",L.it,"%.0fs"%(time.time()-t0),flush=True);return
  out.write("S\n");cnt[1]+=1
  if dep>13:print("TOO DEEP",lo,hi,flush=True);raise SystemExit
  h=w/2
  for i in (0,1):
    for j in (0,1):rec(a+i*h,b+j*h,h,dep+1,h2 if w<.3 else None)
if __name__=='__main__':
  root=[float(v) for v in os.environ.get('ROOT','0,0,1').split(',')]
  HEAD="%d %s\n"%(len(KN),' '.join('%g %g'%k for k in KN));out.write(HEAD)
  rec(root[0],root[1],root[2],0,None);out.write("E\n");out.close();print("done",cnt,"%.0fs"%(time.time()-t0))
