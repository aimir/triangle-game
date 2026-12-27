// Certifier for the two-state criterion. Table: nA nZ / a_i / z_j / p_i / Lambda_ij (rows i). usage: cert5 table maxdepth [verbose]
// Lambda bilinear on the table grid, p linear in a. Blocks = sub-rectangles of table cells; adaptive subdivision of pairs.
#include <bits/stdc++.h>
using namespace std; typedef vector<double> D;
int nA,nZ;D a,z,p,L,I;double sl=1e-7;int sa0=8,sz0=4;
double lam(int i,int j){return L[i*(nZ+1)+j];}
double Na(int i,double x){double d=x-a[i];double q=p[i]+(p[i+1]-p[i])*d/(a[i+1]-a[i]);return exp(-(I[i]+(p[i]+q)/2*d));}
struct B{int i,j,m;double a0,a1,z0,z1;double nu,need;double q[9],K[9];bool top,live;};
void fill(B&b){int i=b.i,j=b.j;double ha=a[i+1]-a[i],hz=z[j+1]-z[j];b.nu=b.z1*Na(i,b.a0);double w0=(b.z0-z[j])/hz,w1=(b.z1-z[j])/hz,u0=(b.a0-a[i])/ha,u1=(b.a1-a[i])/ha;
 double pm=max(p[i]+(p[i+1]-p[i])*u0,p[i]+(p[i+1]-p[i])*u1);
 auto la=[&](double u,double w){return (lam(i,j)*(1-u)+lam(i+1,j)*u)*(1-w)+(lam(i,j+1)*(1-u)+lam(i+1,j+1)*u)*w;};
 double lm=min(min(la(u0,w0),la(u0,w1)),min(la(u1,w0),la(u1,w1)));double G=(1-b.a0)*(1-b.a0)/2-lm;b.live=G>0;b.top=b.z1>=1;b.need=b.top?pm*G:0;b.m=0;if(!b.live)return;
 for(int c=i-1;c<=i+1;c++){if(c<0||c>=nA||(c<i&&b.a0>a[i])||(c>i&&b.a1<a[i+1]))continue;
  for(int r=j-1;r<=j+1;r++){if(r<0||r>=nZ||(r<j&&b.z0>z[j])||(r>j&&b.z1<z[j+1]))continue;
   double Ha=a[c+1]-a[c],Hz=z[r+1]-z[r];double W0=r<j?1:r>j?0:w0,W1=r<j?1:r>j?0:w1,U0=c<i?1:c>i?0:u0,U1=c<i?1:c>i?0:u1;double Z0=r<j?b.z0:r>j?b.z1:b.z0,Z1=r<j?b.z0:b.z1;
   auto da=[&](double w){return((lam(c+1,r)-lam(c,r))*(1-w)+(lam(c+1,r+1)-lam(c,r+1))*w)/Ha;};auto dz=[&](double u){return((lam(c,r+1)-lam(c,r))*(1-u)+(lam(c+1,r+1)-lam(c+1,r))*u)/Hz;};
   double zx=max(dz(U0),dz(U1)),zn=min(dz(U0),dz(U1));if(zn<0){fprintf(stderr,"dLambda/dz<0 at %d %d\n",c,r);exit(1);}
   b.q[b.m]=1-min(-da(W0)-Z0*pm*zx,-da(W1)-Z1*pm*zx);if(b.q[b.m]<0)b.q[b.m]=0;b.K[b.m]=min(1e3,b.z0*zn/G);b.m++;}}}
bool splt(const B&b,B*o){double am=(b.a0+b.a1)/2,zm=(b.z0+b.z1)/2;for(int k=0;k<4;k++){o[k]=b;(k&1?o[k].a0:o[k].a1)=am;(k&2?o[k].z0:o[k].z1)=zm;fill(o[k]);}return true;}
double T=0;
inline bool ok(const B&x,const B&y){double t=T-sl;double R=1-y.nu*x.a1-x.nu*y.a1+t;double h=x.top?x.need*y.nu+sl:0,k=y.top?y.need*x.nu+sl:0;const double n1=h,n2=k;
 if(h+k>R)return false;for(int it=0;it<60;it++){bool c=false;for(int m=0;m<x.m;m++){double A=1-y.nu*x.q[m]+t;if(k>A+x.K[m]*h){if(x.K[m]<=1e-9)return false;h=(k-A)/x.K[m]+1e-12;c=true;}}for(int m=0;m<y.m;m++){double A=1-x.nu*y.q[m]+t;if(h>A+y.K[m]*k){if(y.K[m]<=1e-9)return false;k=(h-A)/y.K[m]+1e-12;c=true;}}if(h+k>R)return false;if(!c)return h>=n1&&k>=n2;}return false;}
int Dm=4;long cnt[16];bool rp=true;vector<array<double,2>> lf;
bool rec(const B&x,const B&y,int d){if(!x.live||!y.live)return true;cnt[d]++;if(ok(x,y))return true;if(d==Dm){if(rp){lf.push_back({(x.a0+x.a1)/2,(x.z0+x.z1)/2});lf.push_back({(y.a0+y.a1)/2,(y.z0+y.z1)/2});}return false;}B u[4],v[4];splt(x,u);splt(y,v);for(auto&q:u)for(auto&w:v)if(!rec(q,w,d+1))return false;return true;}
int main(int c,char**v){ifstream f(v[1]);Dm=atoi(v[2]);int verb=c>3?atoi(v[3]):0;if(c>5){sa0=atoi(v[4]);sz0=atoi(v[5]);}f>>nA>>nZ;a.resize(nA+1);z.resize(nZ+1);p=a;for(auto&x:a)f>>x;for(auto&x:z)f>>x;for(auto&x:p)f>>x;L.resize((nA+1)*(nZ+1));for(auto&x:L)f>>x;if(!f){puts("read error");return 1;}
 I.assign(nA+1,0);for(int i=0;i<nA;i++)I[i+1]=I[i]+(p[i]+p[i+1])/2*(a[i+1]-a[i]);double X=a[nA];
 for(int j=0;j<=nZ;j++)if((1-X)*(1-X)/2-lam(nA,j)>0){puts("G(X)>0");return 1;}if(a[0]!=0||z[0]!=0||z[nZ]!=1||X>=1){puts("grid");return 1;}for(double x:p)if(x<0){puts("p<0");return 1;}
 vector<B> bs;for(int i=0;i<nA;i++)for(int s=0;s<sa0;s++)for(int j=0;j<nZ;j++)for(int w=0;w<sz0;w++){B b;b.i=i;b.j=j;auto e=[](double x,double y,int k,int n){return k==0?x:k==n?y:x+(y-x)*k/n;};b.a0=e(a[i],a[i+1],s,sa0);b.a1=e(a[i],a[i+1],s+1,sa0);b.z0=e(z[j],z[j+1],w,sz0);b.z1=e(z[j],z[j+1],w+1,sz0);fill(b);if(b.live)bs.push_back(b);}
 int n=bs.size();long bad=0;double worst=0;vector<double> nd(n,0);vector<int> ar(n,0);
 for(int x=0;x<n;x++)for(int y=0;y<=x;y++)if(!rec(bs[x],bs[y],0)){bad++;if(!verb)continue;rp=false;double lo=0,hi=.3;for(int k=0;k<11;k++){T=(lo+hi)/2;(rec(bs[x],bs[y],Dm>1?1:0)?hi:lo)=T;}T=0;rp=true;if(hi>nd[x])nd[x]=hi,ar[x]=y;if(hi>nd[y])nd[y]=hi,ar[y]=x;worst=max(worst,hi);}
 double g0=.5-lam(0,nZ);printf("blocks %d bad pairs %ld worst %.6f G(0,1)=%.9f beta0=%.7f sqrt=%.6f counts",n,bad,worst,g0,1/g0,sqrt(1/g0));for(int d=0;d<=Dm;d++)printf(" %ld",cnt[d]);puts("");
 if(verb){vector<int> o(n);iota(o.begin(),o.end(),0);sort(o.begin(),o.end(),[&](int x,int y){return nd[x]>nd[y];});for(int k=0;k<min(verb,n);k++){int x=o[k];if(nd[x]<=0)break;B&b=bs[x],&q=bs[ar[x]];printf(" a=%.3f z=%.3f need %.4f nu %.3f q %.3f K %.3f | a=%.3f z=%.3f need %.4f nu %.3f q %.3f K %.3f: %.5f\n",b.a0,b.z0,b.need,b.nu,b.q[0],b.K[0],q.a0,q.z0,q.need,q.nu,q.q[0],q.K[0],nd[x]);}}
 if(c>6){ofstream o(v[6]);for(auto&q:lf)o<<q[0]<<' '<<q[1]<<'\n';}
 return bad?2:0;}
