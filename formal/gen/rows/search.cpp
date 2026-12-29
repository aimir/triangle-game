// Search for the certificate of `kindBound_table` (TriangleGame/Row/Cert*.lean). Nothing here is trusted: the
// result is rounded and checked by emit.py in exact arithmetic, and then by Lean.
//
// How to run (inside this folder; everything together takes less than one minute):
//   python3 table.py > /tmp/table.txt               (reads the numbers from TriangleGame/Row/Kind.lean)
//   g++ -O2 -o /tmp/search search.cpp
//   /tmp/search /tmp/table.txt 5e-6 > /tmp/cells.txt   (the second argument is the wanted slack)
//   python3 emit.py /tmp/cells.txt                  (writes TriangleGame/Row/CertData*.lean)
//   python3 cover.py                                (writes TriangleGame/Row/CertCover.lean, does not need this program)
//
// For a box of (p,q,f,g) and two multipliers w, w' the bound is half(a,b) + half(b,a), see CertCheck.lean. It is convex
// in (w,w'), so two nested golden section searches find the best pair. If the bound is too large the box is cut in
// the direction that helps most.
#include <cstdio>
#include <cmath>
#include <algorithm>
#include <cstdlib>
using namespace std; typedef double D; const D INF=INFINITY;
struct R{D K,om,al,a1,ga,l,z,ka,ez;}; static R ra,rb; static D Y0,goal;
static D xl(D c,D x){return c==0?0:(x<=0?-INF:c*log(x));}
// maximum of P X + c ln X - a1 Y + Q ln Y over 0<X<=Y<=1, attained at (X,Y)
static void opt(D P,D c,D a1,D Q,D&X,D&Y){
  D x0=P<0?c/(-P):INF; Y=min(1.,Q/a1); if(x0<=Y){X=x0;return;}
  D w=P-a1; X=Y=w<0?min(1.,(c+Q)/(-w)):1;}
static D rest(const R&r,D w,D q){ // sup over U>=V>=0 of the terms `rest`, without -(w+al) f
  D P=w+r.a1,Q=r.ga*q,X,Y,s=0; opt(P,r.l,r.a1,Q,X,Y);
  if(X<r.ez){ D hi=r.om*r.z; opt(P,r.l+hi,r.a1,Q,X,Y); s=hi;
    if(X>r.ez){D lo=0; for(int i=0;i<60;i++){s=.5*(lo+hi);opt(P,r.l+s,r.a1,Q,X,Y); if(X>r.ez)hi=s;else lo=s;}}}
  D c=r.l+s; return r.al+7*r.z*s+P*X+xl(c,X)-r.a1*Y+xl(Q,Y);}
static D typeA(D k,D w){ return 2*w>=k?0:(2*w<=-k?-2*w:(k-2*w)*(k-2*w)/(4*k));}
static D typeB(D k,D w,D e){ D m=k-w-e; return m<=2*e?2*e:(m+2*e)*(m+2*e)/(4*m);}
// maximum over f in [f1,f2] of q (bracket of the plays) - wt f, with the best tangent of f ln(1/f)
static D plays(const R&r,D wt,D w2,D q,D f1,D f2){
  if(q==0)return max(-wt*f1,-wt*f2);
  D A=typeA(r.ka,w2),k=q==INF?1:q; if(q==INF)wt=0;
  D C1=-wt*f1+k*(-(1-f1)-r.ga*f1+max(A,typeB(r.ka,w2,r.a1*(1-f1)))),C2=-wt*f2+k*(-(1-f2)-r.ga*f2+max(A,typeB(r.ka,w2,r.a1*(1-f2))));
  D c=exp((C2-C1)/(k*r.ga*(f2-f1))); c=min(f2,max(f1,c)); if(!(c>1e-9))c=1e-9;
  D l=log(c); return max(C1+k*r.ga*(c-f1*l),C2+k*r.ga*(c-f2*l));}
struct C{D p1,p2,q1,q2,f1,f2,g1,g2;};
static D half(const R&r,const R&o,D w,D w2,D q1,D q2,D f1,D f2){ D wt=w+r.al;
  D x=rest(r,w,q1)+plays(o,wt,w2,q1,f1,f2); if(q2<INF)return max(x,rest(r,w,q2)+plays(o,wt,w2,q2,f1,f2));
  return plays(o,0,w2,INF,f1,f2)>1e-10?INF:x;}
static D cell(D w,D w2,const C&c){ D x=half(ra,rb,w,w2,c.q1,c.q2,c.f1,c.f2); if(x==INF)return INF; return x+half(rb,ra,w2,w,c.p1,c.p2,c.g1,c.g2);}
static D W1,W2; static const D G1=.381966011250105,G2=1-G1;
static D best(const C&c,int it){
  D bst=INF; bool done=false;
  auto in=[&](D w){D lo=-rb.al,hi=rb.ka+1,m=INF; D a=lo+(hi-lo)*G1,b=lo+(hi-lo)*G2,fa=cell(w,a,c),fb=cell(w,b,c);
    for(int i=0;i<it;i++){ if(fa<bst){bst=fa;W1=w;W2=a;} if(fb<bst){bst=fb;W1=w;W2=b;} if(bst<=goal){done=true;return bst;} m=min(m,min(fa,fb));
      if(fa<=fb&&fa<INF){hi=b;b=a;fb=fa;a=lo+(hi-lo)*G1;fa=cell(w,a,c);}else{lo=a;a=b;fa=fb;b=lo+(hi-lo)*G2;fb=cell(w,b,c);}} return m;};
  D lo=-ra.al,hi=ra.ka+1; D a=lo+(hi-lo)*G1,b=lo+(hi-lo)*G2,fa=in(a);if(done)return bst;D fb=in(b);
  for(int i=0;i<it&&!done;i++){ if(fa<=fb&&fa<INF){hi=b;b=a;fb=fa;a=lo+(hi-lo)*G1;fa=in(a);}else{lo=a;a=b;fa=fb;b=lo+(hi-lo)*G2;fb=in(b);}}
  return bst;}
static long ncell,nfail; static int maxd;
static void rec(C c,int d){ // prints the tree in prefix order: "L w+al w'+al'" or "S coordinate cut"
  if(nfail)return;
  D v=best(c,44); if(v<=goal){ncell++;maxd=max(maxd,d);printf("L %.12f %.12f\n",W1+ra.al,W2+rb.al);return;}
  if(d>40){fprintf(stderr,"open: p[%g,%g] q[%g,%g] f[%g,%g] g[%g,%g] excess %g\n",c.p1,c.p2,c.q1,c.q2,c.f1,c.f2,c.g1,c.g2,v-goal); nfail++;return;}
  auto mid=[&](D a,D b){return b==INF?max(1.,2*a):.5*(a+b);};
  C bl,br; D bv=INF,bm=0; int bk=-1;
  for(int k=0;k<4||(k==4&&bk<0);k++){C l=c,r=c; D m; int j=k<4?k:(c.p2==INF?0:1);
    if(j==0){m=mid(c.p1,c.p2);l.p2=r.p1=m;} if(j==1){m=mid(c.q1,c.q2);l.q2=r.q1=m;}
    if(j==2){m=mid(c.f1,c.f2);l.f2=r.f1=m;} if(j==3){m=mid(c.g1,c.g2);l.g2=r.g1=m;}
    if(k==4){bl=l;br=r;bk=j;bm=m;break;}
    D a=max(best(l,26),goal),b=max(best(r,26),goal); D s=max(a,b)+.3*min(a,b); if(s<bv){bv=s;bl=l;br=r;bk=k;bm=m;} if(max(a,b)<=goal)break;}
  printf("S %d %.20g\n",bk,bm); rec(bl,d+1);rec(br,d+1);}
int main(int argc,char**argv){ if(argc<3)return 2; FILE*f=fopen(argv[1],"r"); D gl=atof(argv[2]),x[15];int li=0;long tot=0;
  while(fscanf(f,"%lf",x)==1){for(int i=1;i<15;i++)if(fscanf(f,"%lf",x+i)!=1)return 1; li++;
    auto mk=[&](D*y){R r{y[0],y[1],y[2],y[3],y[4],y[5],y[6]};r.ka=r.K-r.al;r.ez=exp(-7*r.z);return r;}; ra=mk(x+1);rb=mk(x+8);Y0=x[0]; goal=Y0-gl;
    printf("LINE %d\n",li); ncell=nfail=0;maxd=0;rec(C{0,INF,0,INF,0,1,0,1},0);fprintf(stderr,"line %2d: %ld boxes, depth %d%s\n",li,ncell,maxd,nfail?" FAILED":"");tot+=ncell;}
  fprintf(stderr,"total %ld\n",tot);}
