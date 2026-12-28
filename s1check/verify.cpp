// Independent verifier for Proposition "cert" (all three items), for the cover of
// {x_a>=x_b} by the quadtree, and for the box check of Lemma "axis" of s1.tex.
//
// ROUNDING. Everything is interval arithmetic on doubles in round-to-nearest mode;
// each result of + - * / sqrt is widened by |x|*4.5e-16+1e-300 (4 half-ulps, one is
// needed), each result of exp/log by |x|*1e-15+1e-300 (4 ulps or more; libm claims <1).
//
// METHOD (not the one of s1.tex). Coordinates P=e^{-U}, Q=e^{-V} in [0,1], so U,V run over
// [0,infinity) and there is no tail. With p=(P-f)/(2rho), q=(Q-g)/(2rho'):
//   P -> G_a(q;-ln P)  is concave  (derivative (pen'(U)-phi(P;q))/P, and phi(P)/P, -pen'(U) increase in P),
//   q -> G_a(q;U)      is convex   (a maximum of functions affine in q).
// So on [P1,P2]x[Q1,Q2]:  G_a(q;P) <= chord in q of the tangents in P at the centre,
// which is bilinear in (P,Q); the same for G_b; the other terms are affine in P and in Q
// (in type (1) with g=Q: p*T_i(Q) <= p*chord of T_i, T_i convex).  A bilinear function is
// at most its largest corner value.  The error is quadratic in the size of the rectangle.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
#include <ctime>
#include <cstring>
#include <string>
using namespace std;
typedef double D;
static inline D up(D x){return x+(fabs(x)*4.5e-16+1e-300);}
static inline D dn(D x){return x-(fabs(x)*4.5e-16+1e-300);}
struct I{D l,h;I(){l=h=0;}I(D a){l=h=a;}I(D a,D b){l=a;h=b;}};
static inline I operator+(I a,I b){return I(dn(a.l+b.l),up(a.h+b.h));}
static inline I operator-(I a,I b){return I(dn(a.l-b.h),up(a.h-b.l));}
static inline I operator-(I a){return I(-a.h,-a.l);}
static inline I operator*(I a,I b){D x=a.l*b.l,y=a.l*b.h,z=a.h*b.l,w=a.h*b.h;
  return I(dn(min(min(x,y),min(z,w))),up(max(max(x,y),max(z,w))));}
static void die(const char*s){printf("STOP: %s\n",s);exit(2);}
static inline I operator/(I a,I b){if(b.l<=0&&b.h>=0)die("division by an interval with 0");
  D x=a.l/b.l,y=a.l/b.h,z=a.h/b.l,w=a.h/b.h;return I(dn(min(min(x,y),min(z,w))),up(max(max(x,y),max(z,w))));}
static inline I hull(I a,I b){return I(min(a.l,b.l),max(a.h,b.h));}
static inline I imax(I a,I b){return I(max(a.l,b.l),max(a.h,b.h));}
static inline I imin(I a,I b){return I(min(a.l,b.l),min(a.h,b.h));}
static inline I pos(I a){return I(max(a.l,0.),max(a.h,0.));}
static inline I Log(I a){if(a.l<=0)die("log");D x=log(a.l),y=log(a.h);return I(x-(fabs(x)*1e-15+1e-300),y+(fabs(y)*1e-15+1e-300));}
static inline I Exp(I a){D x=exp(a.l),y=exp(a.h);return I(max(0.,x-(x*1e-15+1e-300)),y+(y*1e-15+1e-300));}
static inline I Sqrt(I a){return I(max(0.,dn(sqrt(max(a.l,0.)))),up(sqrt(max(a.h,0.))));}
static inline I sq(I a){I r=a*a;if(a.l<=0&&a.h>=0)r.l=0;return r;}
static I dec(D x){return I(dn(x),up(x));} // a decimal number read as double

// ---------- eta (the numbers of the text, not of the file) ----------
static const int NK=6;
static const D KE[NK]={0,.01,.05,.1,.15,.2},KV[NK]={0,.0036,.0235,.05,.07,.085};
static I ke(int i){return i?dec(KE[i]):I(0);} static I kv(int i){return i?dec(KV[i]):I(0);}
static I slope(int i){return (kv(i+1)-kv(i))/(ke(i+1)-ke(i));} // on [e_i,e_{i+1}]
static I etaP(D x){ // eta at one double x>=0 (nondecreasing)
  if(x>=.2000001)return kv(NK-1);
  int i=0;while(i<NK-2&&x>KE[i+1])i++;                       // x in [KE_i,KE_{i+1}] up to one ulp of a knot
  I r=kv(i)+slope(i)*(I(x)-ke(i)); return I(min(max(r.l-1e-15*(i>0),0.),dn(KV[NK-1])),min(r.h+1e-15*(i>0),up(KV[NK-1])));} // the ulp at a knot costs < 1e-15
static I etaI(I x){return I(etaP(max(x.l,0.)).l,etaP(max(x.h,0.)).h);}
static I intEta(D s){ // int_0^s eta
  I r(0);for(int i=0;i<NK-1;i++){if(s<=KE[i])return r;I a=ke(i),b=s<KE[i+1]?I(s):ke(i+1);
    I ea=kv(i),eb=s<KE[i+1]?etaP(s):kv(i+1);r=r+(b-a)*(ea+eb)*I(.5);}
  return r+(I(s)-ke(NK-1))*kv(NK-1);}
static D PhiUp(D delta){ // an upper bound of Phi(delta)
  if(delta<=0)return 0;D lo=0,hi=100;D d2=up(delta*delta);
  for(int k=0;k<80;k++){D m=.5*(lo+hi);if((I(4)*intEta(m/2)).l>=d2)hi=m;else lo=m;}
  if(!((I(4)*intEta(hi/2)).l>=d2))die("Phi");return hi;}

// ---------- one row of multipliers ----------
struct Row{D eta,sig,om,lN,al[20],el[20],ga[20];};
static int m; static D phb[21]; // phb[i]=phi_i, i=0..m-1 (phi_{m-1}=0), phi_{-1}=1
static inline D bhi(int i){return i?phb[i-1]:1.;} static inline D blo(int i){return phb[i];}
struct G{D v;I s;}; // upper bound of G(q;-ln P) and an enclosure of dG/dP
static I kap,nu;
// q is an interval (tiny); P in (0,1] a double
static G evalG(const Row&r,I q,D P){
  D h[20],H[20];for(int i=0;i<m;i++){h[i]=dn(r.el[i]+dn(q.l*r.ga[i]));H[i]=up(r.el[i]+up(q.h*r.ga[i]));if(h[i]<0)h[i]=0;}
  // upper bound of int_P^1 max_i(al_i-h_i/z)dz; walk down the upper envelope
  int c=0;for(int i=1;i<m;i++){D d=(r.al[i]-h[i])-(r.al[c]-h[c]);if(d>0||(d==0&&r.al[i]<r.al[c]))c=i;}
  D z=1,s=0;int guard=0;
  while(z>P){
    D zb=P;int nx=-1;
    for(int j=0;j<m;j++)if(r.al[j]<r.al[c]){D t=(h[c]-h[j])/(r.al[c]-r.al[j]);if(t>zb&&t<z){zb=t;nx=j;}else if(t>=z&&h[j]<h[c]&&t>zb){zb=z;nx=j;}}
    if(nx>=0&&zb>=z){c=nx;if(++guard>200)die("envelope");continue;}
    D e=0;for(int j=0;j<m;j++)if(j!=c){I da=I(r.al[j])-I(r.al[c]),dh=I(h[j])-I(h[c]);
      e=max(e,(da*I(zb)-dh).h);e=max(e,(da*I(z)-dh).h);} // max_j line_j-line_c is convex: error at the ends
    I seg=I(r.al[c])*(I(z)-I(zb))-(I(h[c])-I(e))*Log(I(z)/I(zb));
    s=up(s+seg.h); z=zb; if(nx>=0)c=nx; if(++guard>200)die("envelope");}
  // pen
  D pl=0;I pd(0);
  if(r.om>0&&r.lN>0&&P<1){I U=pos(-Log(I(P)));I kw=kap*I(r.om);
    if((kw*U).h<=r.lN)pl=(kw*U*U*I(.5)).l;else pl=(I(r.lN)*U-I(r.lN)*I(r.lN)/(I(2)*kw)).l; // both forms are lower bounds or exact
    pl=max(pl,0.);pd=imin(kw*U,I(r.lN));}
  D fl=-1e300,fh=-1e300;for(int i=0;i<m;i++){fl=max(fl,dn(dn(r.al[i]*P)-H[i]));fh=max(fh,up(up(r.al[i]*P)-h[i]));}
  G g;g.v=up(s-pl);g.s=(pd-I(fl,fh))/I(P);return g;}
static D plainG(const Row&r,D q,D P){return evalG(r,I(q),P).v;}

// ---------- branch and bound for sup F ----------
struct Prob{ // one combination
  D f,g;I rho,rhop;D Ca,Cb;int type; // type 2: p*Ca+q*Cb ; type 1: q=0, p*Ca (T with fixed g) ; type 3: q=0, g=Q, p*(T_i(Q)+Ca), i=cls ; type 0: p=q=0
  int cls;};
static long cells;static D best;static const Row*Ra,*Rb;
static inline I PP(const Prob&w,D P){return w.type==0?I(0):pos((I(P)-I(w.f))/(I(2)*w.rho));}
static inline I QQ(const Prob&w,D Q){return w.type!=2?I(0):pos((I(Q)-I(w.g))/(I(2)*w.rhop));}
static inline I Tcl(int i,D z){ // T_i(z) for the row that closes; in type 3 this is *Ra
  if(i==m-1)return I(z);if(z<=0)die("T");return I(z)-I(Ra->ga[i])*Log(I(z));}
static D value(const Prob&w,D P,D Q){ // (nearly) F at a point; only used to choose the threshold
  I p=PP(w,P),q=QQ(w,Q);D s=plainG(*Ra,.5*(q.l+q.h),P)+plainG(*Rb,.5*(p.l+p.h),Q);
  if(w.type==2)s+=p.h*w.Ca+q.h*w.Cb;else if(w.type==1)s+=p.h*w.Ca;else if(w.type==3)s+=p.h*(Tcl(w.cls,Q).h+w.Ca);return s;}
static D bound(const Prob&w,D P1,D P2,D Q1,D Q2){cells++;
  D P0=.5*(P1+P2),Q0=.5*(Q1+Q2);I p[2]={PP(w,P1),PP(w,P2)},q[2]={QQ(w,Q1),QQ(w,Q2)};D Pk[2]={P1,P2},Qk[2]={Q1,Q2};
  G A[2],B[2];A[0]=evalG(*Ra,q[0],P0);A[1]=w.type==2&&Q2>Q1?evalG(*Ra,q[1],P0):A[0];
  B[0]=evalG(*Rb,p[0],Q0);B[1]=w.type!=0&&P2>P1?evalG(*Rb,p[1],Q0):B[0];
  D r=-1e300;
  D c1[2]={0,0};if(w.type==3)for(int k=0;k<2;k++)c1[k]=(Tcl(w.cls,Qk[k])+I(w.Ca)).h;else c1[0]=c1[1]=w.Ca;
  for(int j=0;j<2;j++)for(int k=0;k<2;k++){
    D s=up(up(A[k].v+(A[k].s*(I(Pk[j])-I(P0))).h)+up(B[j].v+(B[j].s*(I(Qk[k])-I(Q0))).h));
    if(w.type)s=up(s+(p[j]*I(c1[k])).h); if(w.type==2)s=up(s+(q[k]*I(w.Cb)).h);
    r=max(r,s);}
  return r;}
static D topBound; // the largest bound of a final rectangle
static Prob argW;static D argP,argQ;static const Row*argA; // where the largest sample was found (only for testF.cpp)
static inline void sample(const Prob&w,D P,D Q){D v=value(w,P,Q);if(v>best){best=v;argW=w;argP=P;argQ=Q;argA=Ra;}}
static const D TOL=2e-6;static long LIMIT=2000000000L;
static void bb(const Prob&w,D P1,D P2,D Q1,D Q2,D b,int dep){ // b=bound of this rectangle
  if(cells>LIMIT)die("too many rectangles");
  if(b<=best+TOL){topBound=max(topBound,b);return;}
  D P0=.5*(P1+P2),Q0=.5*(Q1+Q2);sample(w,P0,Q0);if(b<=best+TOL){topBound=max(topBound,b);return;}
  if(dep>200)die("depth");
  if(P0<=P1||P0>=P2||Q0<=Q1||Q0>=Q2)die("width");
  D a1=bound(w,P1,P0,Q1,Q2),a2=bound(w,P0,P2,Q1,Q2),c1=bound(w,P1,P2,Q1,Q0),c2=bound(w,P1,P2,Q0,Q2);
  bool sp=max(a1,a2)<=max(c1,c2);if(dep%3==2)sp=P2-P1>=Q2-Q1; // the second rule guarantees that both sides shrink
  a1=min(a1,b);a2=min(a2,b);c1=min(c1,b);c2=min(c2,b);
  if(sp){bb(w,P1,P0,Q1,Q2,a1,dep+1);bb(w,P0,P2,Q1,Q2,a2,dep+1);}
  else{bb(w,P1,P2,Q1,Q0,c1,dep+1);bb(w,P1,P2,Q0,Q2,c2,dep+1);}}

struct Cor{I t,A,rho;int tag;}; // equal tags have the same rho
static vector<Cor> corners(D x){ // the set E for x_a=x
  vector<Cor>E;I X(x);E.push_back({I(0),I(0),I(1),100});E.push_back({X,I(0),I(1),100});
  E.push_back({X,X,x==1?I(0):I(1)-X,x==1?0:101});
  vector<pair<I,int>>T;T.push_back({I(0),0});                                     // t=0: rho=eta(0)=0, tag 0 means rho=0
  for(int i=1;i<NK;i++){if(ke(i).l<x)T.push_back({ke(i),i});if((I(1)-ke(i)).l<x)T.push_back({I(1)-ke(i),i});} // more corners than needed do no harm
  if(x==1)T.push_back({X,0});else T.push_back({X,102});
  for(auto&u:T)for(int s=0;s<2;s++){I r=u.second==0?I(0):u.second==102?etaP(min(x,1-x)):kv(u.second);
    E.push_back({u.first,s?u.first:I(0),r,u.second});}
  return E;}
static I Kval(const Row&r,int i,const Cor&c){
  return -I(r.eta)-I(r.sig)*c.t+I(2*r.om)*(c.t-c.A)-I(2*r.al[i])*(I(1)-c.A-c.rho)+I(2*r.el[i])+I(2)*nu*I(r.lN);}
struct RK{I rho;D K;}; // for a class i: pairs (rho, largest K_i)
static vector<RK> reduceK(const Row&r,int i,const vector<Cor>&E,D&recmax){
  vector<RK>v;vector<int>tg;
  for(auto&c:E){D k=Kval(r,i,c).h;if(c.tag==0){for(D z:{blo(i),bhi(i)}){ // condition (rec)
        I T=i==m-1?I(z):I(z)-I(r.ga[i])*Log(I(z));recmax=max(recmax,up(k+T.h));}continue;}
    size_t j=0;for(;j<tg.size();j++)if(tg[j]==c.tag)break;if(j==tg.size()){tg.push_back(c.tag);v.push_back({c.rho,k});}else v[j].K=max(v[j].K,k);}
  return v;}
// maximum of  e*x+s*x^2/2 [+eta(x) or +eta(1-x)]  on [a,b]; mode 0,1,2
static D maxQuad(D e,D s,D a,D b,int mode){
  vector<D>c={a,b};if(mode)for(int i=1;i<NK;i++){D k=mode==1?KE[i]:1-KE[i];if(k>a&&k<b)c.push_back(k);}sort(c.begin(),c.end());
  auto val=[&](D x){I y=I(e)*I(x)+I(s)*sq(I(x))*I(.5);if(mode==1)y=y+etaP(x);if(mode==2){I u=I(1)-I(x);y=y+I(etaP(max(u.l,0.)).l,etaP(max(u.h,0.)).h);}return y.h;};
  D r=-1e300;for(D x:c)r=max(r,val(x));
  // between neighbours (up to an ulp at the knots) the function is a quadratic; concave case: chord slope method
  if(s<0)for(size_t i=0;i+1<c.size();i++){D u=c[i],v=c[i+1];if(v<=u)continue; // max of concave quadratic <= max(ends)+|s|(v-u)^2/8
      // sharper: subdivide
      int n=20000;D st=(v-u)/n;D ends=-1e300;for(int k=0;k<=n;k++){D x=k==n?v:u+k*st;ends=max(ends,val(x));}
      r=max(r,up(ends+up(-s)*up(st*1.001)*up(st*1.001)*.126));}
  return up(r+1e-15);} // 1e-15: knots are doubles, not the exact decimals
static vector<string> lines;
struct Res{D a1,a2,b1,b2,y0,sup,sup0,sup1,sup2,rec;long n;double sec;int full;D rho1;};
static vector<Res> res;
#ifdef HOOK
static void HOOK(Row*,vector<Cor>&,vector<Cor>&,D,D,D);
#endif
static bool leaf(D rho1,int full,Row*R,D a1,D a2,D b1,D b2){
  clock_t t0=clock();long c0=cells;
  if(!(rho1>0&&rho1<=.085))die("rho1");
  // nu=(1/rho1) int_0^rho1 2 eta^{-1};  kappa
  {I r(rho1);I s(0);bool done=false;
    for(int i=0;i<NK-1&&!done;i++){if(rho1>=KV[i+1]){s=s+(kv(i+1)-kv(i))*(ke(i+1)+ke(i));}
      else{I x=ke(i)+(r-kv(i))/slope(i);s=s+(r-kv(i))*(x+ke(i));done=true;}}
    nu=s/r+I(-1e-14,1e-14);kap=r*(I(1)-Exp(-(I(1)/r)));} // 1e-14 for rho1 equal to a knot up to an ulp
  for(int k=0;k<2;k++){Row&r=R[k];if(r.om<0||r.lN<0)die("sign");for(int i=0;i<m;i++)if(r.al[i]<0||r.el[i]<0||r.ga[i]<0)die("sign");if(r.ga[m-1]!=0)die("gamma");}
  D xa=full?1.:a2,xb=b2;vector<Cor>Ea=corners(xa),Eb=corners(xb);
  D recm=-1e300;vector<vector<RK>>Ka(m),Kb(m);for(int i=0;i<m;i++){Ka[i]=reduceK(R[0],i,Ea,recm);Kb[i]=reduceK(R[1],i,Eb,recm);}
  // y0
  D Ya=maxQuad(R[0].eta,R[0].sig,a1,a2,0),Yb=maxQuad(R[1].eta,R[1].sig,b1,b2,0),Ybe=maxQuad(R[1].eta,R[1].sig,b1,b2,1),Yae=maxQuad(R[0].eta,R[0].sig,a1,a2,2);
  D Y=max(up(Ya+Ybe),up(Yae+Yb));D y0=dn(1-Y);
  // all combinations
  vector<Prob>L[3];
  L[0].push_back({0,0,I(1),I(1),0,0,0,0});
  // borders with their classes
  vector<pair<D,int>>bo;bo.push_back({0,m-1});for(int i=0;i<m-1;i++){bo.push_back({phb[i],i});bo.push_back({phb[i],i+1});}
  D sup[3]={-1e300,-1e300,-1e300};
  auto run=[&](const Prob&w,D P1,D P2,D Q1,D Q2,int ty,const Row*x,const Row*y){Ra=x;Rb=y;D keep=topBound;topBound=-1e300;bb(w,P1,P2,Q1,Q2,bound(w,P1,P2,Q1,Q2),0);sup[ty]=max(sup[ty],topBound);topBound=max(topBound,keep);};
  topBound=-1e300;best=-1e300;
  // type 2 problems are listed first to get a good threshold from samples
  auto T=[&](const Row&r,int i,D z){return i==m-1?I(z):I(z)-I(r.ga[i])*Log(I(z));};
  for(auto&F:bo)for(auto&H:bo)for(auto&ka:Ka[H.second])for(auto&kb:Kb[F.second]){
    Prob w;w.type=2;w.f=F.first;w.g=H.first;w.rho=ka.rho;w.rhop=kb.rho;
    w.Ca=(T(R[0],H.second,H.first)+I(ka.K)).h;w.Cb=(T(R[1],F.second,F.first)+I(kb.K)).h;w.cls=0;L[2].push_back(w);}
  Ra=&R[0];Rb=&R[1];
  for(auto&w:L[2])for(int i=1;i<8;i+=2)for(int j=1;j<8;j+=2)sample(w,w.f+(1-w.f)*i/8,w.g+(1-w.g)*j/8);
  run(L[0][0],0,1,0,1,0,&R[0],&R[1]);
  for(int sw=0;sw<2;sw++){const Row*x=&R[sw],*y=&R[1-sw];auto&K=sw?Kb:Ka;
    for(int i=0;i<m;i++)for(auto&k:K[i]){Prob w;w.f=0;w.g=0;w.rho=k.rho;w.rhop=I(1);w.Cb=0;w.cls=i;
      w.type=3;w.Ca=k.K;run(w,0,1,blo(i),bhi(i),1,x,y); // g=Q in class i
      for(int s=0;s<2;s++){D g=s?bhi(i):blo(i);if(s&&i==0)continue; // g=1 only with Q=1: contained in type 3
        w.type=1;w.g=g;w.Ca=(T(*x,i,g)+I(k.K)).h;run(w,0,1,g,1,1,x,y);}}}
  for(auto&w:L[2])run(w,w.f,1,w.g,1,2,&R[0],&R[1]);
  Res q;q.a1=a1;q.a2=a2;q.b1=b1;q.b2=b2;q.y0=y0;q.sup=topBound;q.sup0=sup[0];q.sup1=sup[1];q.sup2=sup[2];q.rec=recm;q.n=cells-c0;q.sec=double(clock()-t0)/CLOCKS_PER_SEC;q.full=full;q.rho1=rho1;res.push_back(q);
#ifdef HOOK
  HOOK(R,Ea,Eb,y0,xa,xb);
#endif
  bool ok=recm<=0&&topBound<y0&&y0>=0;
  printf("%8.6f %8.6f %8.6f %8.6f  y0=%.6f sup=%.6f margin=%.6f (types %.5f %.5f %.5f) rec=%.2e  n=%ld %.1fs %s\n",a1,a2,b1,b2,y0,topBound,y0-topBound,sup[0],sup[1],sup[2],recm,q.n,q.sec,ok?"ok":"FAIL");fflush(stdout);
  return ok;}
#ifndef NOMAIN
static FILE*F;static bool all=true;static int nleaf=0,nskip[4];static D area=0;
static D num(){D v;if(fscanf(F,"%lf",&v)!=1)die("number");return v;}
static int only=-1;
static void tree(D a1,D b1,D w,int dep){ // dyadic numbers: exact
  if(dep>20)die("deep");D a2=a1+w,b2=b1+w;
  // the part x_a>=x_b of the closed square; the rules
  if(b1>=a2){nskip[0]++;area+=w*w;return;}
  D e2=max(b2,1-a1);
  if(e2<=1./256){nskip[1]++;area+=w*w;return;}
  if(dn(1-a2-b2)>etaP(e2).h){nskip[2]++;area+=w*w;return;}
  if(up(PhiUp(1-a1)+PhiUp(1-b1))<dn(1-etaP(e2).h)){nskip[3]++;area+=w*w;return;}
  char t[8];if(fscanf(F,"%7s",t)!=1)die("file too short");
  if(!strcmp(t,"S")){for(int i=0;i<2;i++)for(int j=0;j<2;j++)tree(a1+i*w/2,b1+j*w/2,w/2,dep+1);return;}
  if(strcmp(t,"C"))die("token");
  D rho1=num();int full=(int)num();m=(int)num();if(m<2||m>20)die("m");for(int i=0;i<m-1;i++)phb[i]=num();phb[m-1]=0;
  if(!(phb[0]<1))die("border");for(int i=1;i<m;i++)if(!(phb[i]<phb[i-1]))die("border");
  Row R[2];for(int k=0;k<2;k++){Row&r=R[k];r.eta=num();r.sig=num();r.om=num();r.lN=num();for(int i=0;i<m;i++)r.al[i]=num();for(int i=0;i<m;i++)r.el[i]=num();for(int i=0;i<m-1;i++)r.ga[i]=num();r.ga[m-1]=0;}
  area+=w*w;nleaf++;if(only>=0&&nleaf-1!=only)return;if(!leaf(rho1,full,R,a1,a2,b1,b2))all=false;}

// ---------- Lemma axis: explicit function of (d,b,theta) at e=1/256 ----------
static long acells=0;
static D axisLow(I d,I b,I th,D K,D Kp){ // lower bound on a box
  I lam=kv(1)/ke(1),e(1./256),one(1);I sh=one-dec(1e-4);I Kb=sh*I(K),Kpb=sh*I(Kp);
  if(up(K/256)>.085||up(Kp/256)>.085)die("rho1 in axis");
  I n=pos(b-d*Sqrt((one-th)/lam));
  D s=dn(d.l-(e*(sq(b)*I(.5)+sq(d)*(one-th))).h);
  if(n.l>0){I ex=I(K)/(lam*I(n.l))+d*Sqrt(th/(Kb*I(n.l)));s=dn(s+(I(n.l)*Exp(-ex)).l);}
  I w=sq(b)+sq(d);s=dn(s-(d*Sqrt(w*th*e/Kpb)).h);s=dn(s-Sqrt(I(Kp)*w*e/lam).h);return s;}
static D axisBest(I d,I b,I th){D r=-1e300;static const D g[]={.002,.004,.008,.015,.03,.05,.08,.12,.18,.27,.4,.6,.9,1.4,2,3,4.5,7,10,15,21};
  // K and K' enter different terms: choose each by itself
  D bk=.1,bp=.1,v=-1e300;for(D K:g){D x=axisLow(d,b,th,K,.1);if(x>v){v=x;bk=K;}}v=-1e300;for(D K:g){D x=axisLow(d,b,th,bk,K);if(x>v){v=x;bp=K;}}
  r=axisLow(d,b,th,bk,bp);return r;}
static D axisMin=1e300;static D axT;
static void axis(int piece,D t1,D t2,D h1,D h2,int dep){acells++;
  I d=piece?I(1):I(t1,t2),b=piece?I(t1,t2):I(1);D v=axisBest(d,b,I(h1,h2));
  if(v>axT){axisMin=min(axisMin,v);return;}
  if(dep>40){printf("axis fails near %g %g %g: %g\n",t1,h1,h2,v);die("axis");}
  if(t2-t1>=h2-h1){D c=.5*(t1+t2);axis(piece,t1,c,h1,h2,dep+1);axis(piece,c,t2,h1,h2,dep+1);}
  else{D c=.5*(h1+h2);axis(piece,t1,t2,h1,c,dep+1);axis(piece,t1,t2,c,h2,dep+1);}}
int main(int ac,char**av){
  if(ac<2)die("file");if(ac>2)only=atoi(av[2]);
  F=fopen(av[1],"r");if(!F)die("file");
  if(num()!=NK-1)die("knots");for(int i=1;i<NK;i++)if(num()!=KE[i]||num()!=KV[i])die("eta of the file is not the eta of the text");
  if(only<0){I lam=kv(1)/ke(1);for(D t:{.39,.391,.392,.393}){axT=t;axisMin=1e300;acells=0;axis(0,0,1,0,1,0);axis(1,dn(1-lam.h),1,0,1,0);
    printf("Lemma axis: function > %.3f (needed > .36) proved with %ld boxes\n",axT,acells);if(axisMin<=lam.h)all=false;if(t>.3905)break;}}
  tree(0,0,1,0);char t[8];if(fscanf(F,"%7s",t)!=1||strcmp(t,"E"))die("file end");
  if(area!=1)die("area");
  D mm=1e300,ts=0,mr=-1e300;long n=0;Res w{};for(auto&r:res){n+=r.n;ts+=r.sec;mr=max(mr,r.rec);if(r.y0-r.sup<mm){mm=r.y0-r.sup;w=r;}}
  printf("leaves with certificate %d; skipped by rule: b>=a %d, axis lemma %d, sum %d, both %d; total area %.17g\n",nleaf,nskip[0],nskip[1],nskip[2],nskip[3],area);
  printf("rectangles %ld, time %.1fs, largest value of condition (rec) %.3e\nsmallest margin %.6e in the square %g %g %g %g\n%s\n",n,ts,mr,mm,w.a1,w.a2,w.b1,w.b2,all?"ALL VERIFIED":"NOT VERIFIED");
  return all?0:1;}
#endif
