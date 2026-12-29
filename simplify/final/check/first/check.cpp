// First check of the table (Appendix A of the paper).  g++ -O2 -ffp-contract=off -frounding-math -o check check.cpp ; ./check ../table.txt [line]
// Interval arithmetic, rounded outwards (nextafter after every operation; two steps for log).
// One line of the table: y0   K omega alpha alpha1 gamma l z (row a)   K omega alpha alpha1 gamma l z (row b), decimal numbers.
// (1) linear conditions, (2) M<=y0 for all states of a group, (3) the lines cover all pairs (x,y) that are not treated by hand, with a margin DELTA.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
using namespace std;
const double INF=INFINITY,DELTA=1e-5;
static double dn(double x){return x==-INF?x:nextafter(x,-INF);} static double up(double x){return x==INF?x:nextafter(x,INF);}
struct I{double a,b;I(double x=0):a(x),b(x){}I(double x,double y):a(x),b(y){}};
static I operator+(I x,I y){return{dn(x.a+y.a),up(x.b+y.b)};} static I operator-(I x,I y){return{dn(x.a-y.b),up(x.b-y.a)};}
static double mu(double x,double y){return x==0||y==0?0:x*y;}
static I operator*(I x,I y){double p=mu(x.a,y.a),q=mu(x.a,y.b),r=mu(x.b,y.a),s=mu(x.b,y.b);return{dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))};}
static I inv(I x){return{dn(1/x.b),x.a>0?up(1/x.a):INF};}                                  // for x>=0
static double lgd(double x){return x>0?dn(dn(log(x))):-INF;} static double lgu(double x){return x>0?up(up(log(x))):-INF;}
static I ln(I x){return{lgd(x.a),lgu(x.b)};}
static I hull(I x,I y){return{min(x.a,y.a),max(x.b,y.b)};}
static I Lp(double g){return g>0?I(g)*(I(0)-ln(I(g))):I(0);}                                // L(g)=g ln(1/g) at a point
static I L(I g){I r=hull(Lp(g.a),Lp(g.b));if(g.a<=.37&&g.b>=.36)r.b=max(r.b,.36787944117144239);return r;}
static I pos(I x){return{max(x.a,0.),max(x.b,0.)};} static I neg(I x){return{min(x.a,0.),min(x.b,0.)};}
static I dec(const char*s){double v=atof(s);return v==floor(v)?I(v):I(dn(v),up(v));}       // the decimal number itself lies in this interval
struct Row{I K,om,al,a1,ga,l,z,Ka,wB;};                                                      // Ka=K-alpha, wB=4-5alpha1
struct Line{I y0;Row r[2];};
static const I c=I(dn(sqrt(1/6.)-1e-16),up(sqrt(1/6.)+1e-16));
// State of a group: for each row X=e^{-U}, phi with f=X phi, r=X(1-phi), and the type of the free closing: 0: rho=1-t, 1: rho=1/8.
// v = X1,phi1,t1,X2,phi2,t2.  Computes M and its partial derivatives on a box.
static void eval(const Line&Z,const int*ty,const I*v,I&M,I*D){
  I X[2],ph[2],t[2],f[2],r[2],p[2],de[2],w[2],R[2],cf[2],E[2],one(1);
  for(int i=0;i<2;i++){X[i]=v[3*i];ph[i]=v[3*i+1];t[i]=v[3*i+2];f[i]=X[i]*ph[i];r[i]=pos(X[i]*(one-ph[i]));de[i]=ty[i]?I(4):I(.5)*inv(one-t[i]);p[i]=pos(r[i]*de[i]);}
  M=I(0);I N[2];
  for(int i=0;i<2;i++){const Row&a=Z.r[i];I g=f[1-i];                                      // N: loss per unit of p; closings of row i depend on f of the other row
    N[i]=ty[i]?pos(a.wB*(one-g)*I(.25)-a.ga*L(g)):pos((one-g)-a.ga*L(g));
    M=M+a.al*(one-f[i])+(ty[i]?a.Ka*r[i]:a.Ka*I(.5)*t[i]*r[i])-N[i]*p[i];}
  for(int i=0;i<2;i++){const Row&a=Z.r[i],&b=Z.r[1-i];int o=1-i;I q=p[o];
    // hits of row i: max over V in [0,U] of -alpha1(e^{-V}-X)-gamma q V;  e^{-V}=clip(gamma q/alpha1;X,1).  Decreasing in q, increasing in X.
    auto zt=[&](double q,double x)->I{if(a.a1.b<=0)return q>0&&a.ga.b>0?I(1):I(x);I y=a.ga*I(q)*inv(a.a1);return{min(1.,max(x,y.a)),min(1.,max(x,y.b))};};
    auto H=[&](double q,double x)->I{I y=zt(q,x);if(a.a1.b<=0)return I(0);I s=a.ga*I(q);I g=(s.b==0)?I(0):s*ln(y);return I(0)-a.a1*(y-I(x))+neg(g);};
    I hq{H(q.b,X[i].a).a,H(q.a,X[i].b).b};
    // -omega pen(U)-l U, U=ln(1/X), pen=(zU-7z^2)^+ : increasing in X
    auto Y=[&](double x)->I{if(x<=0)return (a.l.a>0||(a.om.a>0&&a.z.a>0))?I(-INF,-INF):I(0);I U=I(0)-ln(I(x));U=pos(U);return I(0)-a.l*U-a.om*pos(a.z*U-I(7)*a.z*a.z);};
    M=M+hq+I(Y(X[i].a).a,Y(X[i].b).b);
    // derivative in r of the other row (through q), in f and X of row i
    I lz{zt(q.a,X[i].a).a,zt(q.b,X[i].b).b};lz=neg(ln(lz));I gl=a.ga.b==0?I(0):a.ga*lz;
    R[o]=(ty[o]?b.Ka:b.Ka*I(.5)*t[o])-N[o]*de[o]+gl*de[o];
    D[3*o+2]=ty[o]?I(0):r[o]*(b.Ka*I(.5)-(N[o]-gl)*(I(2)*de[o]*de[o]));
    auto s1=[&](double q,double x)->I{if(a.a1.b<=0||x<=0)return a.a1;I y=a.ga*I(q)*inv(I(x));return{min(a.a1.a,y.a),min(a.a1.b,y.b)};};
    auto s2=[&](double x,bool hi)->double{if(x<=0)return INF;I U=pos(I(0)-ln(I(x))),k=a.z*U-I(7)*a.z*a.z;bool on=hi?k.b>=0:k.a>0;I s=a.l+(on?a.om*a.z:I(0));I y=s*inv(I(x));return hi?y.b:y.a;};
    E[i]=I(s1(q.a,X[i].b).a,s1(q.b,X[i].a).b)+I(s2(X[i].b,false),s2(X[i].a,true));
    // d/df of the closings of the other row: -N'(f)*p, N' = -1-gamma L' (type 0), -(1-5/4 alpha1)-gamma L' (type 1), L'=-ln f-1
    I Np=(ty[o]?I(0)-b.wB*I(.25):I(-1))+b.ga+(b.ga.b==0?I(0):b.ga*ln(f[i]));cf[i]=(p[o].b==0)?I(0):I(0)-Np*p[o];cf[i]=pos(cf[i]);}
  for(int i=0;i<2;i++){I F=cf[i]-Z.r[i].al;D[3*i]=ph[i]*F+(one-ph[i])*R[i]+E[i];D[3*i+1]=X[i]*(F-R[i]);}}
struct Box{I v[6];};static long cnt;
static bool below(const Line&Z,const int*ty){vector<Box> st;
  for(int i=0;i<4;i++)for(int j=0;j<4;j++){Box B;B.v[0]=I(i/4.,(i+1)/4.);B.v[3]=I(j/4.,(j+1)/4.);B.v[1]=B.v[4]=I(0,1);B.v[2]=I(0,ty[0]?0:1);B.v[5]=I(0,ty[1]?0:1);st.push_back(B);}
  while(!st.empty()){Box B=st.back();st.pop_back();cnt++;I M,D[6];eval(Z,ty,B.v,M,D);if(M.b<=Z.y0.a)continue;
    I w[6],Mc,Dc[6];double err=0,best=-1;int bi=0;                                        // mean value form: monotone variables go to the better end
    for(int i=0;i<6;i++){double d=up(B.v[i].b-B.v[i].a);if(B.v[i].a==B.v[i].b){w[i]=B.v[i];continue;}double lo=D[i].a,hi=D[i].b,g=max(fabs(lo),fabs(hi));if(!(g>=0))g=INF;
      if(lo>=0)w[i]=I(B.v[i].b);else if(hi<=0)w[i]=I(B.v[i].a);else if(!(g<=1e3))w[i]=B.v[i];else{double m=(B.v[i].a+B.v[i].b)/2;w[i]=I(m);err=up(err+up(g*up(max(m-B.v[i].a,B.v[i].b-m))));}
      double sc=(g>1e3?10:g)*d;if(sc>best)best=sc,bi=i;}
    eval(Z,ty,w,Mc,Dc);if(up(Mc.b+err)<=Z.y0.a)continue;
    double m=(B.v[bi].a+B.v[bi].b)/2;if(B.v[bi].b-B.v[bi].a<1e-10||cnt>400000000){printf("  stuck: types %d%d M<=%.7f y0 %.7f at",ty[0],ty[1],M.b,Z.y0.a);for(auto&u:B.v)printf(" %.6f",u.a);puts("");return false;}
    Box C=B;B.v[bi].b=m;C.v[bi].a=m;st.push_back(B);st.push_back(C);}
  return true;}
static I h(I x){return I(.5)*x*(I(1)-x);}
static double hmax(double a,double b){return a<=.5&&b>=.5?.125:max(h(I(a)).b,h(I(b)).b);}
static double Phi(const Row&m,double s){I x(s),H=(x*x*I(.5)-x*x*x*inv(I(3)))*I(.5);return (x-I(2)*m.Ka*H-m.al*(I(2)*x-x*x)+m.l*(I(2)*x-c*x*x)).b;} // convex in x
static vector<Line> T;static vector<long> used;static long cells;
static bool cover(double x1,double x2,double y1,double y2,int dep){I one(1);
  double H=up(max(hmax(x1,x2),hmax(y1,y2))+DELTA),W=up(1-x1);
  if(y1>=x2)return true;                                                                  // x>=y
  if(max(W,y2)<=.01||W<=.1*y1*(1-1e-15)&&y2<=.9)return true;                              // Lemma (corner)
  if(up(x2+y2)<=dn(1-H)||(((one-I(x1))+(one-I(y1)))*inv(c)).b<=dn(1-H))return true;        // S<=x+y, S<=(1-x+1-y)/c
  cells++;for(size_t i=0;i<T.size();i++){const Line&Z=T[i];double s=up(up(Z.y0.b+max(Phi(Z.r[0],x1),Phi(Z.r[0],x2)))+max(Phi(Z.r[1],y1),Phi(Z.r[1],y2)));if(up(s+H)<=1){used[i]++;return true;}}
  if(dep>18){printf("  not covered: x %.6f y %.6f\n",x1,y1);return false;}
  double xm=(x1+x2)/2,ym=(y1+y2)/2;return cover(x1,xm,y1,ym,dep+1)&&cover(xm,x2,y1,ym,dep+1)&&cover(x1,xm,ym,y2,dep+1)&&cover(xm,x2,ym,y2,dep+1);}
int main(int n,char**v){FILE*F=fopen(v[1],"r");if(!F)return 1;int only=n>2?atoi(v[2]):0;bool all=true;char s[64];
  for(;;){Line Z;if(fscanf(F,"%63s",s)!=1)break;Z.y0=dec(s);for(auto&r:Z.r){I*q[7]={&r.K,&r.om,&r.al,&r.a1,&r.ga,&r.l,&r.z};for(auto u:q){if(fscanf(F,"%63s",s)!=1)return 1;*u=dec(s);if(atof(s)<0)return 1;if(atof(s)==0)*u=I(0);}r.Ka=pos(r.K-r.al);r.wB=I(4)-I(5)*r.a1;}T.push_back(Z);}
  used.assign(T.size(),0);
  for(size_t i=0;i<T.size();i++){if(only&&(int)i+1!=only)continue;bool ok=true;                // the conditions are between decimals; 1e-9 is far below their granularity except for the irrational c
    for(auto&r:T[i].r){I sg=r.al-r.om-c*r.l;ok&=r.a1.a>0&&(r.l+r.om*r.z).a>0&&r.K.b>=r.al.a&&sg.a>=r.a1.b&&sg.a>=(I(.5)*r.Ka).b&&(r.ga+I(2)*r.a1).a<=1&&(r.ga+I(2)*r.a1).b<=1+1e-12;}
    if(!ok){printf("line %zu: conditions fail\n",i+1);all=false;continue;}
    cnt=0;for(int k=0;k<4&&ok;k++){int ty[2]={k/2,k%2};ok&=below(T[i],ty);}
    printf("line %zu: %s (%ld boxes)\n",i+1,ok?"ok":"FAILED",cnt);fflush(stdout);all&=ok;}
  if(!only||only>(int)T.size()){bool ok=cover(0,1,0,1,0);printf("covering: %s (%ld cells; per line:",ok?"ok":"FAILED",cells);for(long u:used)printf(" %ld",u);puts(")");all&=ok;}
  puts(all?"VERIFIED":"NOT VERIFIED");return !all;}
