// Referee's own block checker for "all pairs in SxS are feasible", written from the text of twostate.tex.
// Every block constant is an outward-rounded interval bound; blocks are dyadic pieces (u,w) of a grid cell, so their
// corners are exact even though the decimals a_i, z_j are not binary numbers.  The acceptance test for a pair of blocks is
// evaluated with outward rounding for explicit numbers h,k; the search for h,k (concave maximisation) is heuristic.
// usage: refcheck table maxdepth part parts slack      (slack: extra slack demanded in every inequality, 0 = strict)
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <string>
#include <fstream>
#include <algorithm>
#include <map>
using std::vector;
static inline double up(double x){return x+std::fabs(x)*0x1p-51+1e-300;}
static inline double dn(double x){return x-std::fabs(x)*0x1p-51-1e-300;}
struct Iv{double l,h;Iv(double a=0):l(a),h(a){}Iv(double a,double b):l(a),h(b){}};
static Iv operator+(Iv a,Iv b){return Iv(dn(a.l+b.l),up(a.h+b.h));}
static Iv operator-(Iv a,Iv b){return Iv(dn(a.l-b.h),up(a.h-b.l));}
static Iv operator*(Iv a,Iv b){double x[4]={a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h};return Iv(dn(*std::min_element(x,x+4)),up(*std::max_element(x,x+4)));}
static Iv divpos(Iv a,Iv b){if(!(b.l>0)){puts("division");exit(9);}double x[4]={a.l/b.l,a.l/b.h,a.h/b.l,a.h/b.h};return Iv(dn(*std::min_element(x,x+4)),up(*std::max_element(x,x+4)));}
static Iv dec(const std::string&s){double x=strtod(s.c_str(),0);return Iv(dn(x),up(x));} // enclosure of a decimal
static double expneg_up(double x){ // upper bound of exp(-x), x>=0 : e^x >= sum_{k<=60} x^k/k!
  if(x<0)x=0;double t=1,s=1;for(int k=1;k<=60;k++){t=dn(dn(t*x)/k);if(t<=0)break;s=dn(s+t);}return up(1/s);}
int I,J;vector<Iv> a,z,p,Pint;vector<vector<Iv>> La;double SL=0;
struct Blk{int i,j,d;double u0,u1,w0,w1;bool live,top;double nu,aplus,need;int m;double th[9],ka[9];int kid;};
vector<Blk> T;
static Iv lerp(Iv x,Iv y,double t){return x*(Iv(1.)-Iv(t))+y*Iv(t);} // t exact dyadic, 1-t exact as well
int mk(int i,int j,int d,double u0,double u1,double w0,double w1){Blk b;b.i=i;b.j=j;b.d=d;b.u0=u0;b.u1=u1;b.w0=w0;b.w1=w1;b.kid=-1;b.m=0;
  Iv A0=lerp(a[i],a[i+1],u0),A1=lerp(a[i],a[i+1],u1),Z0=lerp(z[j],z[j+1],w0),Z1=lerp(z[j],z[j+1],w1);if(j==0&&w0==0)Z0=Iv(0.);if(j==J-1&&w1==1)Z1=Iv(1.);
  b.aplus=A1.h;b.top=(j==J-1&&w1==1);
  Iv H=a[i+1]-a[i];Iv in=Pint[i]+H*(p[i]*Iv(u0)+(p[i+1]-p[i])*Iv(u0*u0/2));  // u0 has few bits: u0*u0/2 exact
  b.nu=up(Z1.h*expneg_up(in.l));
  double pm=std::max(lerp(p[i],p[i+1],u0).h,lerp(p[i],p[i+1],u1).h);
  double G=-1e9;for(int s=0;s<2;s++)for(int t=0;t<2;t++){double u=s?u1:u0,w=t?w1:w0;Iv A=s?A1:A0;Iv l=lerp(lerp(La[i][j],La[i+1][j],u),lerp(La[i][j+1],La[i+1][j+1],u),w);Iv g=(Iv(1.)-A)*(Iv(1.)-A)*Iv(.5)-l;G=std::max(G,g.h);}
  // G is convex in a and linear in z on a cell, so its maximum over a block is attained at a corner
  b.live=G>0;b.need=b.top?up(pm*std::max(G,0.)):0;
  if(b.live)for(int c=i-1;c<=i+1;c++)for(int r=j-1;r<=j+1;r++){ if(c<0||c>=I||r<0||r>=J)continue;if(c<i&&u0!=0)continue;if(c>i&&u1!=1)continue;if(r<j&&w0!=0)continue;if(r>j&&w1!=1)continue;
    // B cap D: ranges of the local coordinates in D, and of z
    double U0=u0,U1=u1,W0=w0,W1=w1;Iv z0=Z0,z1=Z1;if(c<i)U0=U1=1;if(c>i)U0=U1=0;if(r<j){W0=W1=1;z1=Z0;}if(r>j){W0=W1=0;z0=Z1;}
    Iv Ha=a[c+1]-a[c],Hz=z[r+1]-z[r];
    auto da=[&](double w){return divpos(lerp(La[c+1][r]-La[c][r],La[c+1][r+1]-La[c][r+1],w),Ha);};
    auto dz=[&](double u){return divpos(lerp(La[c][r+1]-La[c][r],La[c+1][r+1]-La[c+1][r],u),Hz);};
    double zmax=std::max(dz(U0).h,dz(U1).h),zmin=std::min(dz(U0).l,dz(U1).l);if(zmin<0)zmin=0; // d_z Lambda>=0 is checked exactly on the decimals
    double pmz=up(pm*std::max(zmax,0.));double t=-1e9;for(int e=0;e<2;e++){Iv q=Iv(1.)+da(e?W1:W0)+(e?z1:z0)*Iv(0,pmz);t=std::max(t,q.h);}
    b.th[b.m]=std::max(t,0.);b.ka[b.m]=std::max(0.,dn(dn(z0.l*zmin)/G));if(b.ka[b.m]>1e6)b.ka[b.m]=1e6;b.m++;}
  T.push_back(b);return T.size()-1;}
int kids(int x){if(T[x].kid<0){Blk b=T[x];double um=(b.u0+b.u1)/2,wm=(b.w0+b.w1)/2;int k=mk(b.i,b.j,b.d+1,b.u0,um,b.w0,wm);mk(b.i,b.j,b.d+1,um,b.u1,b.w0,wm);mk(b.i,b.j,b.d+1,b.u0,um,wm,b.w1);mk(b.i,b.j,b.d+1,um,b.u1,wm,b.w1);T[x].kid=k;}return T[x].kid;}
// rigorous acceptance: strict inequalities (with extra slack SL) for the constants h,k
static FILE*dump=0;static long acc=0;static long every=1;
bool accept0(const Blk&x,const Blk&y,double h,double k);
bool accept(const Blk&x,const Blk&y,double h,double k){bool r=accept0(x,y,h,k);if(r&&dump&&acc++%every==0)for(int e=0;e<1;e++)fprintf(dump,"%d %d %.17g %.17g %.17g %.17g %d %d %.17g %.17g %.17g %.17g %.17g %.17g\n",x.i,x.j,x.u0,x.u1,x.w0,x.w1,y.i,y.j,y.u0,y.u1,y.w0,y.w1,h,k);return r;}
bool accept0(const Blk&x,const Blk&y,double h,double k){if(!(h>=0&&k>=0))return false;double nx=x.nu,ny=y.nu;
  if(!(up(up(up(ny*x.aplus)+up(nx*y.aplus))+up(up(h+k)+SL))<1))return false;
  if(x.top&&!(h>up(up(x.need*ny)+SL)))return false;if(y.top&&!(k>up(up(y.need*nx)+SL)))return false;
  for(int m=0;m<x.m;m++)if(!(up(up(k+up(ny*x.th[m]))+SL)<dn(1+dn(x.ka[m]*h))))return false;
  for(int m=0;m<y.m;m++)if(!(up(up(h+up(nx*y.th[m]))+SL)<dn(1+dn(y.ka[m]*k))))return false;return true;}
bool find(const Blk&x,const Blk&y){const double e=SL+2e-10;double nx=x.nu,ny=y.nu,R=1-ny*x.aplus-nx*y.aplus-e,h0=x.top?x.need*ny+e:0,k0=y.top?y.need*nx+e:0;if(h0+k0>R)return false;
  double Ax[9],Ay[9],k1=R-h0;for(int m=0;m<x.m;m++){Ax[m]=1-ny*x.th[m]-e;if(x.ka[m]<1e-9)k1=std::min(k1,Ax[m]);}for(int m=0;m<y.m;m++)Ay[m]=1-nx*y.th[m]-e;
  if(k1<k0)return false;double hl=0,hu=0;
  auto phi=[&](double k){hl=h0;for(int m=0;m<x.m;m++)if(x.ka[m]>=1e-9)hl=std::max(hl,(k-Ax[m])/x.ka[m]);hu=R-k;for(int m=0;m<y.m;m++)hu=std::min(hu,Ay[m]+y.ka[m]*k);return hu-hl;};
  auto tr=[&](double k){return phi(k)>=0&&(accept(x,y,hl,k)||accept(x,y,(hl+hu)/2,k));};
  if(tr(k0)||tr(k1))return true;double lo=k0,hi=k1;for(int t=0;t<60&&hi-lo>1e-13;t++){double c=lo+(hi-lo)*.4,d=lo+(hi-lo)*.6;double fc=phi(c);if(fc>=0&&tr(c))return true;double fd=phi(d);if(fd>=0&&tr(d))return true;if(fc<fd)lo=c;else hi=d;}return false;}
int Dm;long cnt[64],und=0;struct Rec{double g;int x,y;};vector<std::pair<int,int>> bad;
void rec(int x,int y,int d){if(!T[x].live||!T[y].live)return;cnt[d]++;if(find(T[x],T[y]))return;if(d==Dm){und++;if(bad.size()<5)bad.push_back({x,y});return;}if(und>200000)return;
  int u=kids(x),v=kids(y);for(int s=0;s<4;s++)for(int t=0;t<4;t++)rec(u+s,v+t,d+1);}
// exact comparison of non-negative decimals via scaled integers (at most 12 decimals)
long long sc(const std::string&s){size_t q=s.find('.');std::string t=q==std::string::npos?s:s.substr(0,q);std::string f=q==std::string::npos?"":s.substr(q+1);if(s.find_first_not_of("0123456789.")!=std::string::npos||f.size()>12){printf("bad token %s\n",s.c_str());exit(3);}f.resize(12,'0');return atoll((t+f).c_str());}
int main(int c,char**v){std::ifstream f(v[1]);Dm=atoi(v[2]);int part=c>3?atoi(v[3]):0,parts=c>4?atoi(v[4]):1;SL=c>5?atof(v[5]):0;if(c>7){dump=fopen(v[6],"w");every=atol(v[7]);}
  f>>I>>J;auto rd=[&](int n){vector<std::string> r(n);for(auto&s:r)if(!(f>>s)){puts("short");exit(3);}return r;};auto sa=rd(I+1),sz=rd(J+1),sp=rd(I+1);vector<vector<std::string>> sL;for(int i=0;i<=I;i++)sL.push_back(rd(J+1));std::string x;if(f>>x){puts("trailing data");return 3;}
  const long long ONE=1000000000000LL;bool ok=sc(sa[0])==0&&sc(sz[0])==0&&sc(sz[J])==ONE&&sc(sa[I])<ONE;for(int i=0;i<I;i++)ok&=sc(sa[i])<sc(sa[i+1]);for(int j=0;j<J;j++)ok&=sc(sz[j])<sc(sz[j+1]);
  for(int i=0;i<=I;i++)for(int j=0;j<J;j++)ok&=sc(sL[i][j])<=sc(sL[i][j+1]);{__int128 t=ONE-sc(sa[I]);for(int j=0;j<=J;j++)ok&=(t*t<=(__int128)2*ONE*sc(sL[I][j]));}
  printf("exact table conditions (grid, d_zLambda>=0, G(X,.)<=0): %s\n",ok?"ok":"FAIL");if(!ok)return 3;
  for(auto&s:sa)a.push_back(dec(s));for(auto&s:sz)z.push_back(dec(s));for(auto&s:sp)p.push_back(dec(s));a[0]=z[0]=Iv(0.);z[J]=Iv(1.);for(auto&r:sL){vector<Iv> q;for(auto&s:r)q.push_back(dec(s));La.push_back(q);}
  Pint.push_back(Iv(0.));for(int i=0;i<I;i++)Pint.push_back(Pint[i]+(p[i]+p[i+1])*Iv(.5)*(a[i+1]-a[i]));
  int n=I*J;T.reserve(1<<22);for(int i=0;i<I;i++)for(int j=0;j<J;j++)mk(i,j,0,0,1,0,1);
  long t=0;for(int x=0;x<n;x++)for(int y=x;y<n;y++)if(t++%parts==part){rec(x,y,0);if(und>200000)break;}
  long tot=0;int dmx=0;for(int d=0;d<=Dm;d++){tot+=cnt[d];if(cnt[d])dmx=d;}printf("slack %.3g part %d/%d: pairs examined %ld, deepest level %d, blocks %zu, UNDECIDED %ld\n",SL,part,parts,tot,dmx,T.size(),und);
  for(auto&q:bad)for(int e=0;e<2;e++){Blk&b=T[e?q.second:q.first];printf("   %s a in [%.6f..] z in [%.6f..] cell %d,%d",e?"|":"undecided",lerp(a[b.i],a[b.i+1],b.u0).l,lerp(z[b.j],z[b.j+1],b.w0).l,b.i,b.j);if(e)puts("");}
  return und?2:0;}
