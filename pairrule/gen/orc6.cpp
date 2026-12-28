// Oracle of the generator (lower bounds for the vertex maximum); not part of the proof.
// separation oracle with exact cuts. zeta=0 model with eta hypothesis.
#include <cmath>
#include <vector>
#include <algorithm>
#include <cstring>
using namespace std;typedef vector<double> vd;
static int m,nu;static double nuN,K2,ph[20];static vd ug,eu;
static double OP[2][40][3];static int NO[2];
struct Side{double eta,sg,om,lN,a[20],l[20],g[20],r[40],k[40][20];int no;};
static Side S[2];
static double lnph(int i){return -log(ph[i]);}
extern "C" void init(int m_,double nuN_,double K2_,const double*ph_,int nu_,const double*u){m=m_;nuN=nuN_;K2=K2_;for(int i=0;i<m;i++)ph[i]=ph_[i];nu=nu_;ug.assign(u,u+nu);eu.resize(nu);for(int i=0;i<nu;i++)eu[i]=exp(-ug[i]);}
extern "C" void setops(int s,int n,const double*o){NO[s]=n;for(int i=0;i<n*3;i++)OP[s][i/3][i%3]=o[i];}
static void setup(Side&s,const double*y,int id){s.no=NO[id];s.eta=y[0];s.sg=y[1];s.om=y[2];s.lN=y[3];for(int i=0;i<m;i++){s.a[i]=y[4+i];s.l[i]=y[4+m+i];s.g[i]=i<m-1?y[4+2*m+i]:0;}
 for(int o=0;o<s.no;o++){double t=OP[id][o][0],A=OP[id][o][1],r=OP[id][o][2];s.r[o]=r;for(int j=0;j<m;j++)s.k[o][j]=-s.eta-s.sg*t+2*s.om*(t-A)+2*s.l[j]+2*nuN*s.lN-2*(1-A-r)*s.a[j];}}
static double uT(const Side&s,double U){double c=2*s.om*K2;return c*U<=s.lN?U:s.lN/c;}
static double pen(const Side&s,double U){double t=uT(s,U);return s.om*K2*t*t+s.lN*(U-t);}
// exact path. if cu: accumulate closings per class cu[0..m-1], hits cu[m..2m-1]
static double path(const Side&s,double U,double q,double*cu){double h=1,u=0,c[20],I=0;for(int i=0;i<m;i++)c[i]=s.l[i]+q*s.g[i];int k=0;for(int i=1;i<m;i++){double d=(s.a[i]-c[i])-(s.a[k]-c[k]);if(d>0||(d==0&&s.a[i]<s.a[k]))k=i;}
 while(u<U){double hn=0;int n=-1;for(int i=0;i<m;i++)if(s.a[i]<s.a[k]&&c[i]<c[k]){double t=(c[k]-c[i])/(s.a[k]-s.a[i]);if(n<0||t>hn){hn=t;n=i;}}
  double un=U;if(n>=0){if(hn>h)hn=h;double w=hn>0?-log(hn):1e300;if(w<U)un=max(w,u);else n=-1;}
  double h2=n>=0?hn:exp(-U);I+=s.a[k]*(h-h2)-c[k]*(un-u);if(cu){cu[k]+=h-h2;cu[m+k]+=un-u;}u=un;h=h2;if(n<0)break;k=n;}
 return I-pen(s,U);}
static void hits(const Side&s,double p,double*H){for(int h=0;h<nu;h++)H[h]=0;double c[20];for(int i=0;i<m;i++)c[i]=s.l[i]+p*s.g[i];for(int h=0;h<nu-1;h++){double b=-1e18,de=eu[h]-eu[h+1],du=ug[h+1]-ug[h];for(int i=0;i<m;i++)b=max(b,s.a[i]*de-c[i]*du);H[h+1]=H[h]+b;}for(int h=0;h<nu;h++)H[h]-=pen(s,ug[h]);}
// a state: closed flags, options o0,o1 (-1 open), final heights f,g with classes fc,gc; ex: g (or f) equals e^-U exactly
struct St{double v;int o[2];double fin[2];int cl[2];bool ex[2];double U[2];}; // fin[0]=f (row a), cl[0]=class of f; closings of side 0 use g=fin[1],cl[1]
static double T(const Side&s,double g,int j){return g+(j<m-1&&s.g[j]>0?-s.g[j]*log(g):0);}
static double val(const St&w){double p[2];for(int s=0;s<2;s++)p[s]=w.o[s]<0?0:max(0.,exp(-w.U[s])-w.fin[s])/(2*S[s].r[w.o[s]]);
 double v=path(S[0],w.U[0],p[1],0)+path(S[1],w.U[1],p[0],0);for(int s=0;s<2;s++)if(w.o[s]>=0){double g=w.ex[1-s]?exp(-w.U[1-s]):w.fin[1-s];v+=p[s]*(T(S[s],g,w.cl[1-s])+S[s].k[w.o[s]][w.cl[1-s]]);}return v;}
static void range(const St&w,int s,double&lo,double&hi){lo=0;hi=ug[nu-1]+4;if(w.ex[s]){int j=w.cl[s];lo=j?-log(ph[j-1]):0;if(ph[j]>0)hi=-log(ph[j]);}else if(w.fin[s]>0)hi=-log(w.fin[s]);}
static void polish(St&w){w.v=val(w);double step=.06;for(int it=0;it<14;it++){bool mv=false;for(int s=0;s<2;s++){double lo,hi;range(w,s,lo,hi);double c0=w.U[s],v0=w.v,a=max(lo,c0-step),b=min(hi,c0+step);
   w.U[s]=a;double va=val(w);w.U[s]=b;double vb=val(w);double best=c0,bv=v0;if(va>bv){bv=va;best=a;}if(vb>bv){bv=vb;best=b;}
   if(a<c0&&c0<b){double d1=(v0-va)/(c0-a),d2=(vb-v0)/(b-c0);if(d1>d2){double x=.5*(a+c0)+d1/(d1-d2)*.5*(b-a);x=min(max(x,a),b);w.U[s]=x;double vx=val(w);if(vx>bv){bv=vx;best=x;}}}
   w.U[s]=best;if(bv>v0+1e-13)mv=true;w.v=bv;}
  if(!mv)step*=.35;else step*=.8;}}
// out: each row: val, rhs, coefficients (2*M) of side multipliers in M(state)
extern "C" int oracle(const double*y,double*outp,int maxrows,double cutoff){
 int M=4+3*m-1;setup(S[0],y,0);setup(S[1],y+M,1);vector<St> C;
 vd H0[2];for(int s=0;s<2;s++){H0[s].resize(nu);hits(S[s],0,&H0[s][0]);}
 {St w;w.o[0]=w.o[1]=-1;w.fin[0]=w.fin[1]=0;w.cl[0]=w.cl[1]=m-1;w.ex[0]=w.ex[1]=false;for(int s=0;s<2;s++)w.U[s]=ug[max_element(H0[s].begin(),H0[s].end())-H0[s].begin()];w.v=val(w);C.push_back(w);}
 static vector<vd> HP[2];
 for(int s=0;s<2;s++){HP[s].assign(m*40*nu,vd());for(int fi=0;fi<m;fi++){double f=fi?ph[fi-1]:0;for(int o=0;o<S[s].no;o++)for(int U=0;U<nu;U++){double r=eu[U]-f;if(r<=1e-9)break;vd&w=HP[s][(fi*40+o)*nu+U];w.resize(nu);hits(S[1-s],r/(2*S[s].r[o]),&w[0]);}}}
 for(int s=0;s<2;s++)for(int o=0;o<S[s].no;o++)for(int j=0;j<m;j++){double hi=j?ph[j-1]:2,lo=ph[j];
  double B[3]={-1e18,-1e18,-1e18};int bu[3],bv[3];
  for(int V=0;V<nu;V++){double e=eu[V];double tv[3];bool ok[3]={e>=lo-1e-12&&e<=hi+1e-12,j<m-1&&e>=lo-1e-12,j>0&&e>=hi-1e-12};if(ok[0])tv[0]=T(S[s],e,j);if(ok[1])tv[1]=T(S[s],lo,j);if(ok[2])tv[2]=T(S[s],hi,j);
   for(int U=0;U<nu;U++){double p=eu[U]/(2*S[s].r[o]);double b=H0[s][U]+HP[s][o*nu+U][V]+p*S[s].k[o][j];for(int t=0;t<3;t++)if(ok[t]&&b+p*tv[t]>B[t]){B[t]=b+p*tv[t];bu[t]=U;bv[t]=V;}}}
  for(int t=0;t<3;t++)if(B[t]>cutoff){St w;w.v=B[t];w.o[s]=o;w.o[1-s]=-1;w.fin[s]=0;w.cl[s]=m-1;w.ex[s]=false;w.ex[1-s]=t==0;w.cl[1-s]=j;w.fin[1-s]=t==1?lo:t==2?hi:0;w.U[s]=ug[bu[t]];w.U[1-s]=ug[bv[t]];C.push_back(w);}}
 for(int fi=0;fi<m;fi++)for(int gi=0;gi<m;gi++){double f=fi?ph[fi-1]:0,g=gi?ph[gi-1]:0;
  for(int o0=0;o0<S[0].no;o0++)for(int o1=0;o1<S[1].no;o1++){double ea=-1e18,eb=-1e18;int ca=0,cb=0;
   for(int d=0;d<2;d++){int gc=gi?gi-1+d:m-1,fc=fi?fi-1+d:m-1;double t=T(S[0],g,gc)+S[0].k[o0][gc];if(t>ea){ea=t;ca=gc;}t=T(S[1],f,fc)+S[1].k[o1][fc];if(t>eb){eb=t;cb=fc;}}
   double c0=1/(2*S[0].r[o0]),c1=1/(2*S[1].r[o1]);double BB=-1e18;int bU=0,bV=0;
   for(int U=0;U<nu;U++){double r0=eu[U]-f;if(r0<=1e-9)break;double p=r0*c0;const vd&w=HP[0][(fi*40+o0)*nu+U];double b0=p*ea;for(int V=0;V<nu;V++){double r1=eu[V]-g;if(r1<=1e-9)break;double v=HP[1][(gi*40+o1)*nu+V][U]+w[V]+b0+r1*c1*eb;if(v>BB){BB=v;bU=U;bV=V;}}}
   if(BB>cutoff){St w;w.v=BB;w.o[0]=o0;w.o[1]=o1;w.fin[0]=f;w.fin[1]=g;w.cl[0]=cb;w.cl[1]=ca;w.ex[0]=w.ex[1]=false;w.U[0]=ug[bU];w.U[1]=ug[bV];C.push_back(w);}}}
 sort(C.begin(),C.end(),[](const St&a,const St&b){return a.v>b.v;});if((int)C.size()>maxrows)C.resize(maxrows);
 for(auto&w:C)polish(w);sort(C.begin(),C.end(),[](const St&a,const St&b){return a.v>b.v;});
 int W=2+2*M;for(size_t i=0;i<C.size();i++){St&w=C[i];double*R=outp+i*W;memset(R,0,W*sizeof(double));R[0]=w.v;double p[2];for(int s=0;s<2;s++)p[s]=w.o[s]<0?0:max(0.,exp(-w.U[s])-w.fin[s])/(2*S[s].r[w.o[s]]);
  for(int s=0;s<2;s++){double*c=R+2+s*M;double cu[40]={0};path(S[s],w.U[s],p[1-s],cu);for(int k=0;k<m;k++){c[4+k]+=cu[k];c[4+m+k]-=cu[m+k];if(k<m-1)c[4+2*m+k]-=p[1-s]*cu[m+k];}
   double t=uT(S[s],w.U[s]);c[2]-=K2*t*t;c[3]-=w.U[s]-t;
   if(w.o[s]>=0){int o=w.o[s],j=w.cl[1-s];double g=w.ex[1-s]?exp(-w.U[1-s]):w.fin[1-s],tt=OP[s][o][0],A=OP[s][o][1],r=OP[s][o][2];R[1]+=p[s]*g;c[0]-=p[s];c[1]-=p[s]*tt;c[2]+=2*p[s]*(tt-A);c[3]+=2*nuN*p[s];c[4+m+j]+=2*p[s];c[4+j]-=2*(1-A-r)*p[s];if(j<m-1)c[4+2*m+j]-=p[s]*log(g);}}}
 return C.size();}
