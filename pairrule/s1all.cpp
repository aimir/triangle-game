// Verifier for the theorem "1-S_ab >= eta(e_ab) for every beta>2" (see s1.tex, section on the certificate).
// usage: s1all certificate-file ; prints one line per box, last line VERIFIED or FAILED.
// beta=2, total mass 1. e=max(min(x_a,x_b),1-max(x_a,x_b)); eta piecewise linear, constant after the last knot.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <vector>
#include <algorithm>
using namespace std;
static const double UMAX=32, EPS=1e-7, ESTAR=1./256;     // cut of U=ln(1/h); allowance for rounding; range of the analytic lemma
static int m,nk; static double ph[24],ke[12],kv[12];     // classes i: [ph[i],ph[i-1]], ph[-1]=1, ph[m-1]=0 ; knots of eta, ke[0]=kv[0]=0
static double nu,K2; static long cells=0; static const long MAXC=400000000;
static void fail(const char*s){printf("FAILED: %s\n",s);exit(1);}
static double eta(double e){for(int i=1;i<nk;i++)if(e<=ke[i])return kv[i-1]+(kv[i]-kv[i-1])*(e-ke[i-1])/(ke[i]-ke[i-1]);return kv[nk-1];}
// int_0^t eta, and the largest measure mu of levels with 4 int_0^{mu/2} eta <= d^2 (lemma "both nearly complete")
static double Ieta(double t){double r=0;for(int i=1;i<nk;i++){double u=min(t,ke[i]);if(u>ke[i-1])r+=(kv[i-1]+eta(u))/2*(u-ke[i-1]);}if(t>ke[nk-1])r+=kv[nk-1]*(t-ke[nk-1]);return r;}
static double Phi(double d){double lo=0,hi=8;for(int i=0;i<60;i++){double x=(lo+hi)/2;if(4*Ieta(x/2)<=d*d)lo=x;else hi=x;}return hi;}
struct Side{double eta,sg,om,lN,a[24],l[24],g[24];int no;double r[48],K[48][24];};
// ---- functions of one side: phi, path integrals, penalty
static double phi(const Side&s,double h,double q){double b=-1e300;for(int i=0;i<m;i++)b=max(b,s.a[i]*h-s.l[i]-q*s.g[i]);return b;}
static double pen(const Side&s,double U){double c=s.om*K2;if(2*c*U<=s.lN)return c*U*U;return s.lN*U-s.lN*s.lN/(4*c);}
static double dpen(const Side&s,double U){return min(2*s.om*K2*U,s.lN);}
static void path(const Side&s,double U,double q,double&I,double&G){ // I=int_0^U phi(e^-v;q)dv, G=int_0^U gamma_{i(v)}dv
  double h=1,u=0,c[24];for(int i=0;i<m;i++)c[i]=s.l[i]+q*s.g[i];
  int k=0;for(int i=1;i<m;i++){double d=(s.a[i]-c[i])-(s.a[k]-c[k]);if(d>0||(d==0&&s.a[i]<s.a[k]))k=i;}
  I=0;G=0;
  while(u<U){double hn=0;int n=-1;for(int i=0;i<m;i++)if(s.a[i]<s.a[k]&&c[i]<c[k]){double t=(c[k]-c[i])/(s.a[k]-s.a[i]);if(n<0||t>hn||(t==hn&&s.a[i]<s.a[n])){hn=t;n=i;}}
    double un=U;if(n>=0){if(hn>h)hn=h;double w=hn>0?-log(hn):1e300;if(w<U)un=max(w,u);else n=-1;}
    double h2=n>=0?hn:exp(-U);I+=s.a[k]*(h-h2)-c[k]*(un-u);G+=s.g[k]*(un-u);u=un;h=h2;if(n<0)break;k=n;}}
// ---- M(U,V) for one combination: a: hits U then one closing down to f; b: hits V then closing down to g
struct Term{bool ex;double E,gam;};                      // value of the final g for a: E, or E+e^-V+gam*V
struct Prob{const Side*A,*B;double f,g,ca,cb,Eb;Term T;}; // p=(e^-U-f)ca, q=(e^-V-g)cb
static double val(const Prob&P,double U,double V){double hu=exp(-U),hv=exp(-V),p=max(0.,hu-P.f)*P.ca,q=max(0.,hv-P.g)*P.cb,i,j,x;path(*P.A,U,q,i,x);path(*P.B,V,p,j,x);
  return i+j-pen(*P.A,U)-pen(*P.B,V)+p*(P.T.ex?P.T.E+hv+P.T.gam*V:P.T.E)+q*P.Eb;}
static bool below(const Prob&P,double U1,double U2,double V1,double V2,double y0,int dep){
  if(++cells>MAXC)return false;double c=val(P,.5*(U1+U2),.5*(V1+V2));
  if(c>y0){printf("  value %.7f > %.7f at U=%.4f V=%.4f f=%g g=%g ca=%g cb=%g\n",c,y0,.5*(U1+U2),.5*(V1+V2),P.f,P.g,P.ca,P.cb);return false;}
  double hu1=exp(-U1),hu2=exp(-U2),hv1=exp(-V1),hv2=exp(-V2);
  double p2=max(0.,hu1-P.f)*P.ca,p1=max(0.,hu2-P.f)*P.ca,q2=max(0.,hv1-P.g)*P.cb,q1=max(0.,hv2-P.g)*P.cb;
  double t,Gb_hi,Gb_lo,Ga_hi,Ga_lo;path(*P.B,V2,p1,t,Gb_hi);path(*P.B,V1,p2,t,Gb_lo);path(*P.A,U2,q1,t,Ga_hi);path(*P.A,U1,q2,t,Ga_lo);
  // dM/dU = phi_a(e^-U;q) - pen_a'(U) - ca e^-U (T(V)-Gb(p;V))
  double Tlo=P.T.E,Thi=P.T.E;if(P.T.ex){Tlo+=hv2+P.T.gam*V1;Thi+=hv1+P.T.gam*V2;}
  double wlo=Tlo-Gb_hi,whi=Thi-Gb_lo;
  double r_hi=max(P.ca*hu1*whi,P.ca*hu2*whi),r_lo=min(P.ca*hu1*wlo,P.ca*hu2*wlo);
  double dUhi=phi(*P.A,hu1,q1)-dpen(*P.A,U1)-r_lo,dUlo=phi(*P.A,hu2,q2)-dpen(*P.A,U2)-r_hi;
  // dM/dV = phi_b(e^-V;p) - pen_b'(V) - cb e^-V (Eb-Ga(q;U)) + p(gam-e^-V)
  double w2lo=P.Eb-Ga_hi,w2hi=P.Eb-Ga_lo;double s_hi=max(P.cb*hv1*w2hi,P.cb*hv2*w2hi),s_lo=min(P.cb*hv1*w2lo,P.cb*hv2*w2lo);
  double dVhi=phi(*P.B,hv1,p1)-dpen(*P.B,V1)-s_lo,dVlo=phi(*P.B,hv2,p2)-dpen(*P.B,V2)-s_hi;
  if(P.T.ex){double a1=P.T.gam-hv1,a2=P.T.gam-hv2;dVhi+=max(max(p1*a2,p2*a2),0.);dVlo+=min(min(p1*a1,p2*a1),0.);}
  double eU=max(fabs(dUhi),fabs(dUlo))*.5*(U2-U1),eV=max(fabs(dVhi),fabs(dVlo))*.5*(V2-V1);
  if(c+eU+eV<=y0)return true;
  if(dep>90)return false;
  if(eU>=eV){double u=.5*(U1+U2);return below(P,U1,u,V1,V2,y0,dep+1)&&below(P,u,U2,V1,V2,y0,dep+1);}
  double v=.5*(V1+V2);return below(P,U1,U2,V1,v,y0,dep+1)&&below(P,U1,U2,v,V2,y0,dep+1);}
// ---- one side: multipliers, corners (t,A,rho) of the set of plays
static double pmax;
static void setup(Side&s,const double*y,double x){
  s.eta=y[0];s.sg=y[1];s.om=y[2];s.lN=y[3];if(s.om<0||s.lN<0)fail("negative multiplier");
  for(int i=0;i<m;i++){s.a[i]=y[4+i];s.l[i]=y[4+m+i];s.g[i]=i<m-1?y[4+2*m+i]:0;if(s.a[i]<0||s.l[i]<0||s.g[i]<0)fail("negative multiplier");}
  vector<vector<double>> C;                       // corners
  C.push_back({0,0,1});C.push_back({x,0,1});C.push_back({x,x,1-x});
  vector<double> T;T.push_back(0);T.push_back(x);for(int i=1;i<nk;i++){if(ke[i]<x)T.push_back(ke[i]);if(1-ke[i]<x)T.push_back(1-ke[i]);}
  for(double t:T)for(int d=0;d<2;d++)C.push_back({t,d?t:0,eta(min(t,1-t))});
  s.no=0;for(auto&c:C){double t=c[0],A=c[1],r=c[2],CC=1-A-r;double K[24];for(int i=0;i<m;i++)K[i]=-s.eta-s.sg*t+2*s.om*(t-A)-2*CC*s.a[i]+2*s.l[i]+2*nu*s.lN;
    if(r<=1e-12){ // rho=0: the coefficient of p must be <=0 for every final value
      for(int i=0;i<m;i++)for(int d=0;d<2;d++){double g=d?ph[i]:(i?ph[i-1]:1);double v=g+(i<m-1?-s.g[i]*log(g):0)+K[i];if(v>-EPS)fail("coefficient at rho=0 is positive");}
      continue;}
    s.r[s.no]=r;for(int i=0;i<m;i++)s.K[s.no][i]=K[i];s.no++;}
}
// max over x in [lo,hi] of eta0 x + sg x^2/2 + w*eta(side a: 1-x, side b: x)
static double Ymax(const Side&s,double lo,double hi,int w,int side){vector<double> X;X.push_back(lo);X.push_back(hi);for(int i=1;i<nk;i++){double t=side?ke[i]:1-ke[i];if(t>lo&&t<hi)X.push_back(t);}sort(X.begin(),X.end());
  auto F=[&](double x){return s.eta*x+s.sg*x*x/2+(w?eta(side?x:1-x):0.);};double r=-1e300;
  for(size_t i=0;i<X.size();i++)r=max(r,F(X[i]));
  if(s.sg<0)for(size_t i=0;i+1<X.size();i++){double u=X[i],v=X[i+1];if(v<=u)continue;double sl=(F(v)-F(u))/(v-u)-s.sg*(u+v)/2;double t=-sl/s.sg;if(t>u&&t<v)r=max(r,F(t));} // F is quadratic on [u,v]
  return r;}
static bool check(double r1,int full,const double*y,double a1,double a2,double b1,double b2){ // full=1: use the larger set of plays of a with t<=1
  if(!(r1>0&&r1<=kv[nk-1]))fail("rho1");
  {double J=0,yy=0,ee=0;for(int i=1;i<nk&&yy<r1;i++){if(kv[i]<=kv[i-1])continue;double y2=min(r1,kv[i]),e2=ke[i-1]+(ke[i]-ke[i-1])*(y2-kv[i-1])/(kv[i]-kv[i-1]);J+=(ee+e2)*(y2-yy);yy=y2;ee=e2;}nu=J/r1*(1+1e-12);} // (1/r1) int_0^r1 2 eta^-1
  K2=r1*(1-exp(-1/r1))/2*(1-1e-12);
  static Side S[2];int M=4+3*m-1;setup(S[0],y,full?1:a2);setup(S[1],y+M,b2);
  double Y=max(Ymax(S[0],a1,a2,0,0)+Ymax(S[1],b1,b2,1,1),Ymax(S[0],a1,a2,1,0)+Ymax(S[1],b1,b2,0,1));
  double amax=0,gmax=0,Km=0,rm=1;for(int s=0;s<2;s++){for(int i=0;i<m;i++){amax=max(amax,S[s].a[i]);gmax=max(gmax,S[s].g[i]);for(int o=0;o<S[s].no;o++)Km=max(Km,fabs(S[s].K[o][i]));}for(int o=0;o<S[s].no;o++)rm=min(rm,S[s].r[o]);}
  double tail=exp(-UMAX)*(2*amax+(Km+1+gmax*(UMAX+20))/rm);
  double y0=1-Y-tail-3*EPS;long c0=cells;bool ok=y0>=0;Term Z={false,0,0};
  if(ok){Prob P={&S[0],&S[1],0,0,0,0,0,Z};ok=below(P,0,UMAX,0,UMAX,y0,0);}          // both open (p=q=0)
  for(int s=0;s<2&&ok;s++)for(int o=0;o<S[s].no&&ok;o++)for(int j=0;j<m&&ok;j++){    // side s closed, other side open, final value of the other side in class j
    double hi=j?ph[j-1]:1,lo=ph[j],V0=j?-log(hi):0,V1=lo>0?-log(lo):UMAX,gm=S[s].g[j],K=S[s].K[o][j],ca=1/(2*S[s].r[o]);
    Prob P={&S[s],&S[1-s],0,0,ca,0,0,{true,K,gm}};ok=below(P,0,UMAX,V0,V1,y0,0);
    if(ok&&j<m-1){P.T={false,K+lo+gm*V1,0};ok=below(P,0,UMAX,0,V1,y0,0);}
    if(ok&&j>0){P.T={false,K+hi+gm*V0,0};ok=below(P,0,UMAX,0,V0,y0,0);}}
  for(int i=0;i<m&&ok;i++)for(int k=0;k<m&&ok;k++){double f=i?ph[i-1]:0,g=k?ph[k-1]:0; // both closed, final values f,g in {0, class borders}
    for(int o=0;o<S[0].no&&ok;o++)for(int w=0;w<S[1].no&&ok;w++){double Ea=-1e300,Eb=-1e300;
      for(int d=0;d<2;d++){int gc=k?k-1+d:m-1,fc=i?i-1+d:m-1;Ea=max(Ea,g+(k?S[0].g[gc]*-log(g):0)+S[0].K[o][gc]);Eb=max(Eb,f+(i?S[1].g[fc]*-log(f):0)+S[1].K[w][fc]);}
      Prob P={&S[0],&S[1],f,g,1/(2*S[0].r[o]),1/(2*S[1].r[w]),Eb,{false,Ea,0}};
      ok=below(P,0,f>0?-log(f):UMAX,0,g>0?-log(g):UMAX,y0,0);}}
  printf("box [%.7g,%.7g]x[%.7g,%.7g] rho1=%.5f y0=%.5f cells=%ld %s\n",a1,a2,b1,b2,r1,y0,cells-c0,ok?"ok":"NOT ok");fflush(stdout);return ok;}
// ---- analytic lemma for e<=ESTAR: lower bound of (1-S)/e on small boxes of (d,b,theta)
static double lemma(double lam){double worst=1e9,e=ESTAR;const int n=400;
  static double Ks[60];for(int i=0;i<60;i++)Ks[i]=.02*pow(1.12,i);
  for(int part=0;part<2;part++)for(int i=0;i<n;i++)for(int j=0;j<n;j++){
    double d1=part?1:i/(double)n,d2=part?1:(i+1)/(double)n,b1=part?1-lam+lam*i/n:1,b2=part?1-lam+lam*(i+1)/n:1,t1=j/(double)n,t2=(j+1)/(double)n;
    double nn=max(0.,b1-d2*sqrt((1-t1)/lam)),B=b2*b2+d2*d2,x=1e9,er=1e9;
    for(double K:Ks){if(K*e>kv[nk-1])break;double kk=K*(1-1e-4);if(nn>0)x=min(x,K/(lam*nn)+d2*sqrt(t2/(kk*nn)));er=min(er,sqrt(B*t2*e/kk)*d2+sqrt(K*B*e/lam));}
    double v=d1-e*(b2*b2/2+d2*d2*(1-t1))+(nn>0?nn*exp(-x):0)-er;worst=min(worst,v);}
  return worst;}
static FILE*F;static int nbox=0;static bool all=true;
static double num(){double v;if(fscanf(F,"%lf",&v)!=1)fail("bad number");return v;}
static void rec(double a,double b,double w){ // the square [a,a+w]x[b,b+w]
  if(b>=a+w)return;                                  // exchange a and b
  double e2=min(1.,max(b+w,1-a));
  if(1-(a+w)-(b+w)>eta(e2)+EPS)return;               // S<=x_a+x_b
  if(e2<=ESTAR)return;                               // analytic lemma
  if(Phi(1-a)+Phi(1-b)<1-eta(e2)-EPS)return;         // both nearly complete
  char t[4];if(fscanf(F,"%3s",t)!=1)fail("file too short");
  if(t[0]=='S'){double h=w/2;for(int i=0;i<2;i++)for(int j=0;j<2;j++)rec(a+i*h,b+j*h,h);return;}
  if(t[0]!='C')fail("bad token");
  double r1=num();int full=(int)num();m=(int)num();if(m<2||m>20)fail("m");for(int i=0;i<m-1;i++)ph[i]=num();ph[m-1]=0;if(ph[0]>=1)fail("thresholds");for(int i=1;i<m;i++)if(ph[i]>=ph[i-1])fail("thresholds");
  int N=2*(4+3*m-1);vector<double>y(N);for(double&v:y)v=num();
  nbox++;if(!check(r1,full,&y[0],a,a+w,b,b+w))all=false;}
int main(int c,char**v){if(c<2)return 1;F=fopen(v[1],"r");if(!F)fail("no file");
  nk=1+(int)num();if(nk<2||nk>11)fail("knots");ke[0]=kv[0]=0;for(int i=1;i<nk;i++){ke[i]=num();kv[i]=num();if(ke[i]<=ke[i-1]||kv[i]<kv[i-1]||kv[i]>=ke[i])fail("knots");}
  if(ke[nk-1]>.5||ke[1]<ESTAR)fail("knots");double lam=kv[1]/ke[1];for(int i=1;i<nk;i++)if(kv[i]<lam*ke[i]*(1-1e-13))fail("eta below lambda0 e");
  double L=lemma(lam);printf("lambda0=%.5f, analytic lemma for e<=%.6f: (1-S)/e >= %.5f\n",lam,ESTAR,L);if(L<lam+1e-4)fail("lemma");
  rec(0,0,1);char t[4];if(fscanf(F,"%3s",t)!=1||t[0]!='E')fail("file end");
  printf("%d boxes, %ld cells: %s\n",nbox,cells,all?"VERIFIED":"FAILED");return all?0:1;}
