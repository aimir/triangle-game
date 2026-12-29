// Checks the table of the paper (Part I): (1) the linear conditions, (2) M <= y0 for every line of the table, (3) that the lines cover the remaining pairs (x,y).
// usage: check table.txt        table: one line per inequality:  tau tau' y0  K om al a1 ga l s  K om al a1 ga l s   (row a, row b)
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
using namespace std;
const double INF=1e300,TOL=1e-7;                       // TOL: allowance for rounding (all numbers are < 200)
const double lam=.4,hs=lam/4,c=sqrt(lam/3),C1=1-(1+1/lam)*hs;
struct I{double a,b;};                                 // interval
static I operator+(I x,I y){return{x.a+y.a,x.b+y.b};} static I operator-(I x,I y){return{x.a-y.b,x.b-y.a};}
static double mu(double x,double y){return x==0||y==0?0:x*y;}
static I operator*(I x,I y){double p=mu(x.a,y.a),q=mu(x.a,y.b),r=mu(x.b,y.a),s=mu(x.b,y.b);return{min(min(p,q),min(r,s)),max(max(p,q),max(r,s))};}
static I K_(double x){return{x,x};}
static double lg(double x){return x>0?log(x):-INF;}
static I ln(I x){return{lg(x.a),lg(x.b)};}
static double Lf(double g){return g>0?-g*log(g):0;}
static I L(I g){const double e=exp(-1.);double u=Lf(g.a),v=Lf(g.b);return{min(u,v),g.a<=e&&g.b>=e?e:max(u,v)};}
static I inv(I x){return{1/x.b,x.a>0?1/x.a:INF};}
struct Row{double K,om,al,a1,ga,l,s;};
struct Line{double tau,tp,y0,ka;Row r[2];};
struct Box{I v[6];};                                    // x1,phi1,t1, x2,phi2,t2 ;  f=x1*phi1, r=x1*(1-phi1)
// value M and partial derivatives over a box; ty: 0 closing with rho=1-t, 1 closing with rho=h*
static void eval(const Line&Z,const int*ty,const I*v,I&M,I*D){
  I x[2],ph[2],t[2],f[2],r[2],p[2],pr[2],R[2],cf[2],E[2],cl[2],one=K_(1),N[2],Nd[2];
  for(int i=0;i<2;i++){x[i]=v[3*i];ph[i]=v[3*i+1];t[i]=v[3*i+2];f[i]=x[i]*ph[i];r[i]=x[i]*(one-ph[i]);pr[i]=ty[i]?K_(1/(2*hs)):K_(.5)*inv(one-t[i]);p[i]=r[i]*pr[i];}
  M=K_(0);
  for(int i=0;i<2;i++){const Row&a=Z.r[i];int o=1-i;I g=f[o];double w=ty[i]?1-2*C1*a.a1:1;            // closings of row i depend on f of the other row
    N[i]=K_(w)*(one-g)-K_(a.ga)*L(g);N[i].a=max(N[i].a,0.);Nd[i]=K_(a.ga-w)+K_(a.ga)*ln(g);           // N>=0, N'<=0
    cl[i]=(ty[i]?K_(a.K-a.al)*r[i]:K_(lam*(a.K-a.al))*(t[i]*r[i]))-N[i]*p[i];}
  for(int i=0;i<2;i++){const Row&a=Z.r[i];int o=1-i;                                                  // hits of row i; p of the other row
    // X=max over zeta in [x,1] of -a1(zeta-x)+ga p ln zeta ; decreasing in p, increasing in x
    auto X=[&](double p,double x){double z=a.a1>0?min(1.,max(x,a.ga*p/a.a1)):x;return z<=0?(a.ga*p>0?-INF:0):-a.a1*(z-x)+(z<1?a.ga*p*log(z):0);};
    auto Y=[&](double x){if(x<=0)return a.l>0||(a.s>0&&a.om>0)?-INF:0.;double U=-log(x),k=Z.ka*a.om;return -a.l*U-(k*U<=a.s?k*U*U/2:a.s*U-a.s*a.s/(2*k));};
    M=M+K_(a.al)*(one-f[i])+cl[i]+I{X(p[o].b,x[i].a),X(p[o].a,x[i].b)}+I{Y(x[i].a),Y(x[i].b)};
    auto zt=[&](double p,double x){return a.a1>0?min(1.,max(x,a.ga*p/a.a1)):x;};I lz={lg(zt(p[o].a,x[i].a)),lg(zt(p[o].b,x[i].b))};
    // derivative of M in r of the other row
    const Row&b=Z.r[o];R[o]=(ty[o]?K_(b.K-b.al):K_(lam*(b.K-b.al))*t[o])-N[o]*pr[o]+K_(a.ga)*lz*pr[o];
    if(!ty[o])D[3*o+2]=r[o]*(K_(lam*(b.K-b.al))-(N[o]-K_(a.ga)*lz)*(K_(2)*pr[o]*pr[o]));else D[3*o+2]=K_(0);
    auto q=[&](double p,double x){return x>0?min(a.a1,a.ga*p/x):a.a1;};auto pp=[&](double x){return x>0?(a.l+min(Z.ka*a.om*-log(x),a.s))/x:INF;};
    E[i]=I{q(p[o].a,x[i].b),q(p[o].b,x[i].a)}+I{pp(x[i].b),pp(x[i].a)};cf[i]=K_(0)-Nd[o]*p[o];}
  for(int i=0;i<2;i++){I F=cf[i]-K_(Z.r[i].al);D[3*i]=ph[i]*F+(one-ph[i])*R[i]+E[i];D[3*i+1]=x[i]*(F-R[i]);}}
static long cnt;
static bool below(const Line&Z,const int*ty){ // M<=y0-TOL on the whole box?
  vector<Box> st;for(int i=0;i<4;i++)for(int j=0;j<4;j++)st.push_back({{{i/4.,(i+1)/4.},{0,1},{0,ty[0]?0.:1.},{j/4.,(j+1)/4.},{0,1},{0,ty[1]?0.:1.}}});
  while(!st.empty()){Box B=st.back();st.pop_back();cnt++;I M,D[6];eval(Z,ty,B.v,M,D);if(M.b<=Z.y0-TOL)continue;
    // first order: monotone variables go to the better end, the others to the centre (or stay an interval if the derivative is large)
    I w[6],Mc,Dc[6];double err=0,best=-1;int bi=0;bool ok=true;for(int i=0;i<6;i++){double d=B.v[i].b-B.v[i].a;if(d==0){w[i]=B.v[i];continue;}double lo=D[i].a,hi=D[i].b,g=max(fabs(lo),fabs(hi));
      if(lo>=0)w[i]=K_(B.v[i].b);else if(hi<=0)w[i]=K_(B.v[i].a);else if(g>1e3)w[i]=B.v[i];else{w[i]=K_((B.v[i].a+B.v[i].b)/2);err+=g*d/2;}
      double sc=(g>1e3?10:g)*d;if(sc>best)best=sc,bi=i;}
    {eval(Z,ty,w,Mc,Dc);if(Mc.b+err<=Z.y0-TOL)continue;}
    double d=B.v[bi].b-B.v[bi].a;if(d<1e-9||cnt>400000000){printf("  stuck: types %d%d x %.6f phi %.6f t %.6f | x %.6f phi %.6f t %.6f  M<=%.6f y0 %.6f\n",ty[0],ty[1],B.v[0].a,B.v[1].a,B.v[2].a,B.v[3].a,B.v[4].a,B.v[5].a,M.b,Z.y0);return false;}
    Box C=B;double m=(B.v[bi].a+B.v[bi].b)/2;B.v[bi].b=m;C.v[bi].a=m;st.push_back(B);st.push_back(C);}
  return true;}
static double h(double x){return lam*x*(1-x);}
static double hmax(double a,double b){return a<=.5&&b>=.5?hs:max(h(a),h(b));}
static double Phi(const Line&Z,const Row&m,double x){double H=lam*(x*x/2-x*x*x/3),q=max(Z.tp-c*x,0.);return x-2*(m.K-m.al)*H-m.al*(2*x-x*x)+m.l*(2*x-c*x*x)+m.s*(2*Z.tau*x+(Z.tp*Z.tp-q*q)/c);}
static vector<Line> T;static long cells,used[99];
static bool cover(double x1,double x2,double y1,double y2,int dep){
  double H=max(hmax(x1,x2),hmax(y1,y2)),e=1/64.;
  if(y1>=x2||max(1-x1,y2)<=e||x2+y2<=1-H-TOL||(2-x1-y1)/c<=1-H-TOL)return true;
  cells++;for(size_t i=0;i<T.size();i++){Line&Z=T[i];if(Z.y0+max(Phi(Z,Z.r[0],x1),Phi(Z,Z.r[0],x2))+max(Phi(Z,Z.r[1],y1),Phi(Z,Z.r[1],y2))+H<=1-TOL){used[i]++;return true;}}
  if(dep>16){printf("  not covered: x %.6f y %.6f\n",x1,y1);return false;}
  double xm=(x1+x2)/2,ym=(y1+y2)/2;return cover(x1,xm,y1,ym,dep+1)&&cover(xm,x2,y1,ym,dep+1)&&cover(x1,xm,ym,y2,dep+1)&&cover(xm,x2,ym,y2,dep+1);}
int main(int n,char**v){FILE*f=fopen(v[1],"r");Line Z;bool all=true;int only=n>2?atoi(v[2]):-1;
  while(fscanf(f,"%lf%lf%lf",&Z.tau,&Z.tp,&Z.y0)==3){for(auto&r:Z.r)if(fscanf(f,"%lf%lf%lf%lf%lf%lf%lf",&r.K,&r.om,&r.al,&r.a1,&r.ga,&r.l,&r.s)!=7)return 1;
    double V=(log((1-Z.tau)/Z.tau)+log((1-Z.tp)/Z.tp))/(2*lam);Z.ka=(1-exp(-2*V))/(2*V);T.push_back(Z);}
  for(size_t i=0;i<T.size();i++){if(only>=0&&(int)i!=only)continue;bool ok=T[i].y0>=0;for(auto&r:T[i].r){double q=r.om+c*(r.l+r.s);ok&=r.K>=r.al&&r.al>=q+r.a1&&r.al>=q+lam*(r.K-r.al)&&2*r.a1+r.ga<=1&&r.om>=0&&r.a1>=0&&r.ga>=0&&r.l>=0&&r.s>=0;}
    cnt=0;for(int k=0;k<4&&ok;k++){int ty[2]={k/2,k%2};ok&=below(T[i],ty);}
    printf("line %zu: %s (%ld boxes)\n",i+1,ok?"ok":"FAILED",cnt);fflush(stdout);all&=ok;}
  if(only<0||only>=(int)T.size()){bool ok=cover(0,1,0,1,0);printf("covering: %s (%ld cells; per line:",ok?"ok":"FAILED",cells);for(size_t i=0;i<T.size();i++)printf(" %ld",used[i]);puts(")");all&=ok;}
  puts(all?"VERIFIED":"NOT VERIFIED");return !all;}
