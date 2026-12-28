// Verifier for the certificates of the theorem "S <= 1-z" (see s1.tex).
// usage: s1check certificate-file     (reads the file, prints one line per box, last line VERIFIED or FAILED)
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
#include <string>
using namespace std;
static const double UMAX=16, EPS=1e-6;        // tail cut in U=ln(1/h); allowance for rounding
static double z,K2,X,d0; static int m; static double ph[20]; // classes i=0..m-1: [ph[i],ph[i-1]], ph[-1]=1, ph[m-1]=0
struct Side{double x,eta,sg,om,a[20],l[20],g[20],rho[6],K[6][20];};
struct Env{double phi,X;};
static long cells=0;
static void fail(const char*s){printf("FAILED: %s\n",s);exit(1);}
// value at h of phi(h;q)=max_i(a_i h-l_i-q g_i)
static double phi(const Side&s,double h,double q){double b=-1e300;for(int i=0;i<m;i++)b=max(b,s.a[i]*h-s.l[i]-q*s.g[i]);return b;}
// I=int_0^U phi(e^-v;q)dv ; G=int_0^U gamma_{i(v)}dv, i(v) a maximiser (sel=0: the one with the smallest, sel=1: largest gamma at ties)
static void path(const Side&s,double U,double q,double&I,double&G){
  double h=1,u=0;double c[20];for(int i=0;i<m;i++)c[i]=s.l[i]+q*s.g[i];
  int k=0;for(int i=1;i<m;i++){double d=(s.a[i]-c[i])-(s.a[k]-c[k]);if(d>0||(d==0&&s.a[i]<s.a[k]))k=i;}
  I=0;G=0;
  while(u<U){double hn=0;int n=-1;for(int i=0;i<m;i++)if(s.a[i]<s.a[k]&&c[i]<c[k]){double t=(c[k]-c[i])/(s.a[k]-s.a[i]);if(n<0||t>hn||(t==hn&&s.a[i]<s.a[n])){hn=t;n=i;}}
    double un=U;if(n>=0){if(hn>h)hn=h;double w=hn>0?-log(hn):1e300;if(w<U)un=max(w,u);else n=-1;}
    double h2=n>=0?hn:exp(-U);I+=s.a[k]*(h-h2)-c[k]*(un-u);G+=s.g[k]*(un-u);u=un;h=h2;if(n<0)break;k=n;}
}
// term for the other side's final value: T(h)=const E, or h+gam*ln(1/h) (=e^-V+gam V) for exact values
struct Term{bool ex;double E,gam;};
// maximise M(U,V)=I_a(q;U)-om_a K2 U^2+I_b(p;V)-om_b K2 V^2+p(Ta)+q*Eb, p=(e^-U-f)*ca, q=(e^-V-g)*cb  over a rectangle. (cb=0: b open)
struct Prob{const Side*A,*B;double f,g,ca,cb,Eb;Term T;};
static double val(const Prob&P,double U,double V){double hu=exp(-U),hv=exp(-V),p=max(0.,hu-P.f)*P.ca,q=max(0.,hv-P.g)*P.cb,i,j,x;path(*P.A,U,q,i,x);path(*P.B,V,p,j,x);
  return i+j-(P.A->om*U*U+P.B->om*V*V)*K2+p*(P.T.ex?P.T.E+hv+P.T.gam*V:P.T.E)+q*P.Eb;}
static bool below(const Prob&P,double U1,double U2,double V1,double V2,double y0,int dep){
  cells++;double c=val(P,.5*(U1+U2),.5*(V1+V2));if(c>y0){printf("value %.6f > y0 %.6f at U=%.4f V=%.4f f=%g g=%g ca=%g cb=%g\n",c,y0,.5*(U1+U2),.5*(V1+V2),P.f,P.g,P.ca,P.cb);return false;}
  double hu1=exp(-U1),hu2=exp(-U2),hv1=exp(-V1),hv2=exp(-V2);
  double p2=max(0.,hu1-P.f)*P.ca,p1=max(0.,hu2-P.f)*P.ca,q2=max(0.,hv1-P.g)*P.cb,q1=max(0.,hv2-P.g)*P.cb;
  double t,Gb_hi,Gb_lo,Ga_hi,Ga_lo;path(*P.B,V2,p1,t,Gb_hi);path(*P.B,V1,p2,t,Gb_lo);path(*P.A,U2,q1,t,Ga_hi);path(*P.A,U1,q2,t,Ga_lo);
  // dM/dU = phi_a(e^-U;q)-2 om K2 U - ca e^-U (Ta(V) - Gb(p;V))
  double Tlo=P.T.E,Thi=P.T.E;if(P.T.ex){Tlo+=hv2+P.T.gam*V1;Thi+=hv1+P.T.gam*V2;}
  double wlo=Tlo-Gb_hi,whi=Thi-Gb_lo;
  double r_hi=max(P.ca*hu1*whi,P.ca*hu2*whi),r_lo=min(P.ca*hu1*wlo,P.ca*hu2*wlo);
  double dUhi=phi(*P.A,hu1,q1)-2*P.A->om*K2*U1-r_lo,dUlo=phi(*P.A,hu2,q2)-2*P.A->om*K2*U2-r_hi;
  // dM/dV = phi_b(e^-V;p)-2 om K2 V - cb e^-V (Eb-Ga(q;U)) + p*(gam-e^-V if exact)
  double w2lo=P.Eb-Ga_hi,w2hi=P.Eb-Ga_lo;double s_hi=max(P.cb*hv1*w2hi,P.cb*hv2*w2hi),s_lo=min(P.cb*hv1*w2lo,P.cb*hv2*w2lo);
  double dVhi=phi(*P.B,hv1,p1)-2*P.B->om*K2*V1-s_lo,dVlo=phi(*P.B,hv2,p2)-2*P.B->om*K2*V2-s_hi;
  if(P.T.ex){double a1=P.T.gam-hv1,a2=P.T.gam-hv2;dVhi+=max(max(p1*a2,p2*a2),0.);dVlo+=min(min(p1*a1,p2*a1),0.);}
  double eU=max(fabs(dUhi),fabs(dUlo))*.5*(U2-U1),eV=max(fabs(dVhi),fabs(dVlo))*.5*(V2-V1);
  // one-sided improvement: if the derivative has one sign the bound is the same, so nothing else is needed
  if(c+eU+eV<=y0)return true;
  if(dep>60)return false;
  if(eU>=eV){double u=.5*(U1+U2);return below(P,U1,u,V1,V2,y0,dep+1)&&below(P,u,U2,V1,V2,y0,dep+1);}
  double v=.5*(V1+V2);return below(P,U1,U2,V1,v,y0,dep+1)&&below(P,U1,U2,v,V2,y0,dep+1);}
static void setup(Side&s,const double*y,double x){s.x=x;s.eta=y[0];s.sg=y[1];s.om=y[2];if(s.om<0)fail("om<0");
  for(int i=0;i<m;i++){s.a[i]=y[3+i];s.l[i]=y[3+m+i];s.g[i]=i<m-1?y[3+2*m+i]:0;if(s.a[i]<0||s.l[i]<0||s.g[i]<0)fail("negative multiplier");}
  double T[6][3]={{0,0,z},{x,0,z},{x,x,z},{0,0,1},{x,x,1-x},{x,0,1}}; // corners (t,A,rho) of 0<=A<=t<=x, z<=rho<=1-A
  for(int o=0;o<6;o++){double t=T[o][0],A=T[o][1],r=T[o][2],C=1-A-r;s.rho[o]=r;for(int i=0;i<m;i++)s.K[o][i]=-s.eta-s.sg*t+2*s.om*(t-A)-2*C*s.a[i]+2*(1-z)*s.l[i];}}
static double Ymax(const Side&s,double lo,double hi){double r=max(s.eta*lo+s.sg*lo*lo/2,s.eta*hi+s.sg*hi*hi/2);if(s.sg<0){double t=-s.eta/s.sg;if(t>lo&&t<hi)r=max(r,s.eta*t+s.sg*t*t/2);}return r;}
static bool check(const double*y,double a1,double a2,double b1,double b2){
  static Side S[2];int M=3+3*m-1;setup(S[0],y,a2);setup(S[1],y+M,b2);double Y=Ymax(S[0],a1,a2)+Ymax(S[1],b1,b2);
  double amax=0,Kp=0;for(int s=0;s<2;s++)for(int i=0;i<m;i++){amax=max(amax,S[s].a[i]);for(int o=0;o<6;o++)Kp=max(Kp,S[s].K[o][i]+1+S[s].g[i]*20);}
  double tail=exp(-UMAX)*(2*amax+Kp/z);
  double y0=(X-10*EPS-Y)/(1-z*z)-tail-EPS;long c0=cells;bool ok=y0>=0;
  Term Z={false,0,0};
  // open/open (p=q=0)
  if(ok){Prob P={&S[0],&S[1],0,0,0,0,0,Z};ok=below(P,0,UMAX,0,UMAX,y0,0);}
  // one side closed, the other open
  for(int s=0;s<2&&ok;s++)for(int o=0;o<6&&ok;o++)for(int j=0;j<m&&ok;j++){
    double hi=j?ph[j-1]:1,lo=ph[j],V0=j?-log(hi):0,V1=lo>0?-log(lo):UMAX,gm=S[s].g[j],K=S[s].K[o][j],ca=1/(2*S[s].rho[o]);
    Prob P={&S[s],&S[1-s],0,0,ca,0,0,{true,K,gm}};ok=below(P,0,UMAX,V0,V1,y0,0);
    if(ok&&j<m-1){P.T={false,K+lo+gm*V1,0};ok=below(P,0,UMAX,0,V1,y0,0);}
    if(ok&&j>0){P.T={false,K+hi+gm*V0,0};ok=below(P,0,UMAX,0,V0,y0,0);}}
  // both closed (partly: f,g at a border; or fully: f,g=0)
  for(int i=0;i<m&&ok;i++)for(int k=0;k<m&&ok;k++){double f=i?ph[i-1]:0,g=k?ph[k-1]:0;
    for(int o=0;o<6&&ok;o++)for(int w=0;w<6&&ok;w++){double Ea=-1e300,Eb=-1e300;
      for(int d=0;d<2;d++){int gc=k?k-1+d:m-1,fc=i?i-1+d:m-1;Ea=max(Ea,g+(k?S[0].g[gc]*-log(g):0)+S[0].K[o][gc]);Eb=max(Eb,f+(i?S[1].g[fc]*-log(f):0)+S[1].K[w][fc]);}
      Prob P={&S[0],&S[1],f,g,1/(2*S[0].rho[o]),1/(2*S[1].rho[w]),Eb,{false,Ea,0}};
      ok=below(P,0,f>0?-log(f):UMAX,0,g>0?-log(g):UMAX,y0,0);}}
  printf("box [%.5f,%.5f]x[%.5f,%.5f] y0=%.5f cells=%ld %s\n",a1,a2,b1,b2,y0,cells-c0,ok?"ok":"NOT ok");fflush(stdout);return ok;}
static FILE*F;static int nbox=0;static bool all=true;
static void rec(double a,double b,double w){ // the square [a,a+w]x[b,b+w]
  if(a+b+2*w<X-1e-9)return;       // S<=x_a+x_b<1-z
  if(b>=a+w-1e-12)return;         // exchange a and b
  if(a>=X-d0-1e-12)return;        // corner lemma
  char t[4];if(fscanf(F,"%3s",t)!=1)fail("file too short");
  if(t[0]=='S'){double h=w/2;for(int i=0;i<2;i++)for(int j=0;j<2;j++)rec(a+i*h,b+j*h,h);return;}
  if(t[0]!='C')fail("bad token");
  int N=2*(3+3*m-1);vector<double>y(N);for(double&v:y)if(fscanf(F,"%lf",&v)!=1)fail("bad number");
  nbox++;if(!check(&y[0],a,min(a+w,X-d0),b,min(b+w,X-d0)))all=false;}
int main(int c,char**v){if(c<2)return 1;F=fopen(v[1],"r");if(!F)fail("no file");
  if(fscanf(F,"%lf %d %lf",&z,&m,&d0)!=3||m>16||m<2)fail("header");for(int i=0;i<m-1;i++)if(fscanf(F,"%lf",&ph[i])!=1)fail("header");ph[m-1]=0;
  if(!(z>0&&z<1&&ph[m-1]==0&&ph[0]<1))fail("header");for(int i=1;i<m;i++)if(ph[i]>=ph[i-1])fail("order");
  X=1-z;double Th=(1-z)/z;K2=(1-exp(-Th))/Th/2*(1-1e-12);
  // corner lemma, with u0=1: contradiction for 0<delta<=d0
  double kap=2*K2,lhs=exp(-1.)*(1-d0/2-d0/kap)-z-d0/2-d0/(2*z);printf("z=%g beta=%.8f kappa=%.6f corner lemma slack %.5f\n",z,2/(1-z*z),kap,lhs);if(lhs<1e-6)fail("corner lemma");
  rec(0,0,X);char t[4];if(fscanf(F,"%3s",t)!=1||t[0]!='E')fail("file end");
  printf("%d boxes, %ld cells: %s\n",nbox,cells,all?"VERIFIED":"FAILED");return all?0:1;}
