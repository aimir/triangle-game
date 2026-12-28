// Numerical test of Lemma "ext" and of the program: histories of ONE vertex, M computed directly from
// its definition; random search and hill climbing; compared with y0 and with the supremum found by verify.cpp
// usage: testM certificate verify_output.txt seconds seed
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <array>
#include <random>
#include <algorithm>
#include <ctime>
using namespace std;typedef double D;
static const D ke[6]={0,.01,.05,.1,.15,.2},kv[6]={0,.0036,.0235,.05,.07,.085};
static D eta(D e){if(e>=.2)return .085;for(int i=1;i<6;i++)if(e<=ke[i])return kv[i-1]+(kv[i]-kv[i-1])*(e-ke[i-1])/(ke[i]-ke[i-1]);return .085;}
static D phiD(D d){D lo=0,hi=50;auto J=[](D s){D r=0;int n=2000;for(int i=0;i<n;i++)r+=eta((i+.5)*s/n)*s/n;return r;};for(int k=0;k<40;k++){D m=.5*(lo+hi);if(4*J(m/2)<=d*d)lo=m;else hi=m;}return hi;}
struct Row{D eta,sig,om,lN,al[20],el[20],ga[20];};
struct Leaf{D r1;int full,m;D ph[20];Row R[2];D a1,a2,b1,b2,y0,sup;};
static vector<Leaf>L;static FILE*F;static D num(){D v;if(fscanf(F,"%lf",&v)!=1)exit(3);return v;}
static void tree(D a,D b,D w){D a2=a+w,b2=b+w;if(b>=a2)return;D e=max(b2,1-a);if(1-a2-b2>eta(e)||e<=1./256)return;if(phiD(1-a)+phiD(1-b)<1-eta(e))return;
  char t[8];if(fscanf(F,"%7s",t)!=1)exit(3);if(t[0]=='S'){for(int i=0;i<2;i++)for(int j=0;j<2;j++)tree(a+i*w/2,b+j*w/2,w/2);return;}
  Leaf l;l.r1=num();l.full=num();l.m=num();for(int i=0;i<l.m-1;i++)l.ph[i]=num();l.ph[l.m-1]=0;for(int k=0;k<2;k++){Row&r=l.R[k];r.eta=num();r.sig=num();r.om=num();r.lN=num();for(int i=0;i<l.m;i++)r.al[i]=num();for(int i=0;i<l.m;i++)r.el[i]=num();for(int i=0;i<l.m-1;i++)r.ga[i]=num();r.ga[l.m-1]=0;}
  l.a1=a;l.a2=a2;l.b1=b;l.b2=b2;L.push_back(l);}
// an event: kind 0 hit of class i (label T/N), 1 free closing at (t,A,rho), 2 other closing; amount is a share
struct Ev{int kind,cls,N;D amt,t,A,s;}; // s in [0,1]: rho=lo+s*(1-A-lo)
typedef vector<Ev> Hist;
struct Fin{D p,f;};
static D nu,kap;
static D evalM(const Leaf&l,const Hist h[2]){
  D p[2]={0,0},f[2],u[2][20],c[2][20],uT[2]={0,0},uN[2]={0,0};vector<array<D,4>>cl[2];
  for(int k=0;k<2;k++){D H=1;for(int i=0;i<l.m;i++)u[k][i]=c[k][i]=0;D x=k?l.b2:(l.full?1.:l.a2);
    for(auto&e:h[k]){
      if(e.kind==0){D d=e.amt;c[k][e.cls]+=H*(1-exp(-d));H*=exp(-d);u[k][e.cls]+=d;(e.N?uN:uT)[k]+=d;}
      else{D dr=min(H,H*e.amt);if(e.amt>=.999)dr=H;H-=dr;if(e.kind==1){D t=e.t*x,A=e.A*t,lo=eta(min(t,1-t)),rho=lo+e.s*(1-A-lo);if(rho<1e-9){H+=dr;continue;}D dp=dr/(2*rho);p[k]+=dp;cl[k].push_back({dp,t,A,rho});}}}
    f[k]=max(H,0.);}
  auto cls=[&](D g,int up){for(int i=0;i<l.m;i++)if(g>l.ph[i]||(g==l.ph[i]&&!up))return i;return l.m-1;};
  D M=0;for(int k=0;k<2;k++){const Row&r=l.R[k];D g=f[1-k],q=p[1-k];
    // borders: take the better class when g is within 1e-12 of a border
    D bestT=-1e300;for(int i=0;i<l.m;i++){D hi=i?l.ph[i-1]:1,lo=l.ph[i];if(g>hi+1e-12||g<lo-1e-12)continue;
      D s=0;for(auto&z:cl[k])s+=z[0]*(-r.eta-r.sig*z[1]+2*r.om*(z[1]-z[2])-2*(1-z[2]-z[3])*r.al[i]+2*r.el[i]+2*nu*r.lN+(r.ga[i]>0?r.ga[i]*log(1/g):0));bestT=max(bestT,s);}
    M+=p[k]*g+bestT-kap/2*r.om*uT[k]*uT[k]-r.lN*uN[k];
    for(int i=0;i<l.m;i++)M+=r.al[i]*c[k][i]-r.el[i]*u[k][i]-r.ga[i]*q*u[k][i];}
  return M;}
int main(int ac,char**av){F=fopen(av[1],"r");num();for(int i=0;i<10;i++)num();tree(0,0,1);fclose(F);
  FILE*G=fopen(av[2],"r");char s[600];size_t k=0;while(fgets(s,600,G)){char*q=strstr(s,"y0=");if(!q||!strstr(s,"types"))continue;D y,z;sscanf(q,"y0=%lf sup=%lf",&y,&z);if(k<L.size()){L[k].y0=y;L[k].sup=z;}k++;}
  if(k!=L.size()){printf("leaf count %zu %zu\n",k,L.size());return 1;}
  D sec=atof(av[3]);mt19937_64 rg(atoi(av[4]));auto U=[&](){return uniform_real_distribution<D>(0,1)(rg);};
  long n=0;D worst=-1e300,gapmin=1e300,gapmax=-1e300;vector<D>gaps;
  for(size_t li=0;li<L.size();li++){Leaf&l=L[li];
    {D J=0;int N=200000;for(int i=0;i<N;i++){D y=(i+.5)/N*l.r1;D e=0;for(int j=1;j<6;j++)if(y<=kv[j]){e=ke[j-1]+(y-kv[j-1])*(ke[j]-ke[j-1])/(kv[j]-kv[j-1]);break;}J+=2*e/N;}nu=J;kap=l.r1*(1-exp(-1/l.r1));}
    D lim=sec/L.size();clock_t t0=clock();D top=-1e300;
    auto rnd=[&](){Ev e;D w=U();e.kind=w<.6?0:w<.9?1:2;e.cls=rg()%l.m;e.N=U()<.3;e.amt=e.kind==0?-log(U())*.5:(U()<.4?1:U());e.t=U()<.4?(U()<.5?0:1):U();e.A=U()<.6?(U()<.5?0:1):U();e.s=U()<.7?0:U();
      if(e.kind==1&&U()<.3){D x=ke[1+rg()%5];e.t=min(1.,U()<.5?x:1-x);}return e;};
    while(clock()-t0<lim*CLOCKS_PER_SEC){Hist h[2];for(int a=0;a<2;a++){int c=rg()%7;for(int i=0;i<c;i++)h[a].push_back(rnd());}
      D v=evalM(l,h);n++;int stale=0;D st=.5;
      while(stale<400&&clock()-t0<lim*CLOCKS_PER_SEC){Hist g[2]={h[0],h[1]};int a=rg()%2;D w=U();
        if(w<.12&&g[a].size()<12)g[a].insert(g[a].begin()+rg()%(g[a].size()+1),rnd());
        else if(w<.2&&g[a].size())g[a].erase(g[a].begin()+rg()%g[a].size());
        else if(w<.26&&g[a].size()>1)swap(g[a][rg()%g[a].size()],g[a][rg()%g[a].size()]);
        else if(w<.36&&g[a].size()){ // steer the final value to a border by the last closing
          D tgt=l.ph[rg()%l.m];Hist z[2]={g[0],g[1]};D H=1;Ev e=rnd();e.kind=U()<.8?1:2;for(auto&x:z[a]){if(x.kind==0)H*=exp(-x.amt);else H-=min(H,x.amt>=.999?H:H*x.amt);}if(H<=tgt)continue;e.amt=1-tgt/H;g[a].push_back(e);}
        else if(g[a].size()){Ev&e=g[a][rg()%g[a].size()];D c=U();if(c<.15)e=rnd();else if(c<.6){if(e.kind==0)e.amt=max(0.,e.amt+st*(U()-.5));else e.amt=min(1.,max(0.,e.amt+st*(U()-.5)));}else if(c<.7)e.t=min(1.,max(0.,e.t+st*(U()-.5)));else if(c<.8)e.A=U()<.5?0:1;else if(c<.85)e.s=0;else if(c<.93)e.cls=rg()%l.m;else e.N^=1;}
        D x=evalM(l,g);n++;if(x>v){v=x;h[0]=g[0];h[1]=g[1];stale=0;}else{stale++;st=stale%4==0?.5:stale%4==1?.05:stale%4==2?.005:.0005;}}
      top=max(top,v);}
    D gap=l.sup-top;gapmin=min(gapmin,gap);gapmax=max(gapmax,gap);gaps.push_back(gap);worst=max(worst,top-l.y0);
    if(top>l.sup)printf("EXCEEDS sup of the program: leaf %zu by %.3e\n",li,top-l.sup);}
  sort(gaps.begin(),gaps.end());printf("histories %ld; largest M-y0 = %.6f; (sup of program) - (best history found): min %.2e median %.2e max %.2e\n",n,worst,gapmin,gaps[gaps.size()/2],gapmax);}
