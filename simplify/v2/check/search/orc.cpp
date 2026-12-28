// M(z;state): 7 multipliers per row K,om,al,a1,ga,l,s. state per row: u,f,type,t.  type 0: rho=1-t, type 1: rho=h*=lam/4
#include <cmath>
#include <vector>
#include <algorithm>
#include <cstring>
using namespace std;static double za=1,zb=1,CC=35;static inline double PZ(double z,double u){return max(0.,z*u-CC*z*z/4);}static double ka=.1,lam=.5,hs=.125,C1=.625;static const int NP=7;
extern "C" void setz(double a,double b,double C){za=a;zb=b;CC=C;}
extern "C" void init(double k,double l){ka=k;lam=l;hs=l/4;C1=1-(1+1/l)*hs;}
static inline double L(double g){return g>0?-g*log(g):0;}
struct S{double u[2],f[2],t[2];int o[2];double v;};
static inline double rho(int o,double t){return o?hs:1-t;}
static inline double val1(const double*z,int o,double t,double g){return o?z[0]-((1-g)*(1-2*C1*z[3])-z[4]*L(g))/(2*hs):z[2]+lam*t*(z[0]-z[2])-((1-g)-z[4]*L(g))/(2*(1-t));}
static inline double uT(const double*z,double u){double c=ka*z[1];return c*u<=z[6]?u:z[6]/c;}
static inline double sw(const double*z,double u,double q){double c=z[4]*q;if(z[3]<=c)return 0;if(c<=0)return u;return min(u,log(z[3]/c));}
static inline double hit(const double*z,double u,double q,int row){double v=sw(z,u,q),ev=exp(-v);return z[2]*(1-ev)-z[4]*q*v+(z[2]-z[3])*(ev-exp(-u))-z[5]*u-z[1]*PZ(row?zb:za,u);}
static double val(const double*z0,const double*z1,S&s){double r0=max(0.,exp(-s.u[0])-s.f[0]),r1=max(0.,exp(-s.u[1])-s.f[1]),p=r0/(2*rho(s.o[0],s.t[0])),q=r1/(2*rho(s.o[1],s.t[1]));
 return s.v=r0*val1(z0,s.o[0],s.t[0],s.f[1])+r1*val1(z1,s.o[1],s.t[1],s.f[0])+hit(z0,s.u[0],q,0)+hit(z1,s.u[1],p,1);}
static const double T[]={0,.3,.6,.8,.92,.985};static const int nT=6;
// out row: v, u0,f0,t0,o0,u1,f1,t1,o1, then linear coefficients: const, 7 row0 (om coefficient separately = -uT^2/2, to be multiplied by kappa, plus fixed part 0), 7 row1
extern "C" int oracle(const double*z,double*out,int maxr,int fine){const double*z0=z,*z1=z+NP;
 vector<double> U,F;int nu=fine?50:26,nf=fine?24:12;for(int i=0;i<=nu;i++)U.push_back(4.*pow(i/(double)nu,1.6));U.push_back(6);U.push_back(9);for(int i=0;i<=nf;i++)F.push_back(i/(double)nf);
 struct R{double u,f,r;};vector<R> r;for(double u:U)for(double x:F)r.push_back({u,x*exp(-u),(1-x)*exp(-u)});int n=r.size(),nU=U.size(),nF=F.size();vector<S> C;
 vector<vector<double>>HA(nT+1),HB(nT+1),V0(nT+1),V1(nT+1);
 for(int a=0;a<=nT;a++){int o=a==nT;double t=o?0:T[a],R2=2*rho(o,t);HA[a].resize(nU*n);HB[a].resize(nU*n);V0[a].resize(n);V1[a].resize(n);
  for(int i=0;i<n;i++){double q=r[i].r/R2;for(int k=0;k<nU;k++){HA[a][i*nU+k]=hit(z0,U[k],q,0);HB[a][i*nU+k]=hit(z1,U[k],q,1);}V0[a][i]=val1(z0,o,t,r[i].f);V1[a][i]=val1(z1,o,t,r[i].f);}}
 for(int a=0;a<=nT;a++)for(int b=0;b<=nT;b++){const int B=5;int nb=nU/B+1;vector<S> best(nb*nb);for(auto&s:best)s.v=-1e300;
  for(int i=0;i<n;i++){int ui=i/nF;const double*hb=&HB[a][i*nU];double v1=V1[b][i];for(int j=0;j<n;j++){int uj=j/nF;double v=r[i].r*V0[a][j]+r[j].r*v1+HA[b][j*nU+ui]+hb[uj];S&s=best[(ui/B)*nb+uj/B];if(v>s.v){s.v=v;s.u[0]=U[ui];s.u[1]=U[uj];s.f[0]=r[i].f;s.f[1]=r[j].f;s.o[0]=a==nT;s.o[1]=b==nT;s.t[0]=a==nT?0:T[a];s.t[1]=b==nT?0:T[b];}}}
  for(auto&s:best)if(s.v>-1e299)C.push_back(s);}
 sort(C.begin(),C.end(),[](const S&a,const S&b){return a.v>b.v;});if((int)C.size()>maxr)C.resize(maxr);
 for(auto&s:C){double st=.08;val(z0,z1,s);for(int it=0;it<60;it++){bool mv=false;for(int c=0;c<6;c++)for(int d=-1;d<=1;d+=2){S t=s;int k=c&1;if(c<2){double x=t.f[k]*exp(t.u[k]);t.u[k]=max(0.,t.u[k]+d*st);if(it&1)t.f[k]=min(1.,x)*exp(-t.u[k]);t.f[k]=min(t.f[k],exp(-t.u[k]));}else if(c<4)t.f[k]=min(max(0.,t.f[k]+d*st*.5),exp(-t.u[k]));else{if(t.o[k])continue;t.t[k]=min(max(0.,t.t[k]+d*st),.9999);}if(val(z0,z1,t)>s.v+1e-13){s=t;mv=true;}}if(!mv)st*=.5;}}
 sort(C.begin(),C.end(),[](const S&a,const S&b){return a.v>b.v;});const int W=9+1+2*NP;int m=0;
 for(size_t i=0;i<C.size();i++){S&s=C[i];bool dup=false;for(int j=0;j<m&&!dup;j++){double*R=out+j*W;dup=R[4]==s.o[0]&&R[8]==s.o[1]&&fabs(R[1]-s.u[0])+fabs(R[2]-s.f[0])+fabs(R[3]-s.t[0])+fabs(R[5]-s.u[1])+fabs(R[6]-s.f[1])+fabs(R[7]-s.t[1])<.02;}if(dup)continue;
  double*R=out+m*W;m++;memset(R,0,W*8);R[0]=s.v;double P[2],r_[2];for(int k=0;k<2;k++){r_[k]=max(0.,exp(-s.u[k])-s.f[k]);P[k]=r_[k]/(2*rho(s.o[k],s.t[k]));R[1+4*k]=s.u[k];R[2+4*k]=s.f[k];R[3+4*k]=s.t[k];R[4+4*k]=s.o[k];}
  for(int k=0;k<2;k++){const double*zz=k?z1:z0;double*c=R+10+NP*k,g=s.f[1-k],q=P[1-k],r0=r_[k];
   if(s.o[k]){c[0]=r0;c[3]=(1-g)*C1/hs*r0;c[4]=L(g)/(2*hs)*r0;R[9]-=(1-g)/(2*hs)*r0;}
   else{double t=s.t[k];c[0]=lam*t*r0;c[2]=(1-lam*t)*r0;c[4]=L(g)/(2*(1-t))*r0;R[9]-=(1-g)/(2*(1-t))*r0;}
   double u=s.u[k],v=sw(zz,u,q),t=uT(zz,u);c[2]+=1-exp(-u);c[3]-=exp(-v)-exp(-u);c[4]-=q*v;c[5]-=u;c[1]-=PZ(k?zb:za,u);}}
 return m;}
