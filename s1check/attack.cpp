// Simulation of the normalised model (beta=2, sum of masses = 1-zeta^2, the untouched group O is implicit)
// and a search for bad plans.  usage: attack mode zeta seconds seed [n] [xmin] [emax]
// (emax<1: only pairs with e<=emax and x_b>=.64(1-x_a), the range of Lemma "axis")
// mode 1: smallest (1-S)/eta(e) over pairs with both levels >= xmin ; mode 2: largest <(D_k-L)^+>/nu(rho1) ;
// mode 3: largest M_j-y0 (certificate) ; mode 4: smallest slack of Lemma "pay", second part ;
// mode 5: largest <u^N>/(2 nu x_a)  (hits by edges with D>L)
// All statements of s1.tex are tested on the improved plans at a finer step.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
#include <ctime>
using namespace std;typedef double D;
static const D ke[6]={0,.01,.05,.1,.15,.2},kv[6]={0,.0036,.0235,.05,.07,.085};
static D eta(D e){if(e>=.2)return .085;for(int i=1;i<6;i++)if(e<=ke[i])return kv[i-1]+(kv[i]-kv[i-1])*(e-ke[i-1])/(ke[i]-ke[i-1]);return .085;}
static D etaInv(D y){for(int j=1;j<6;j++)if(y<=kv[j])return ke[j-1]+(y-kv[j-1])*(ke[j]-ke[j-1])/(kv[j]-kv[j-1]);return .2;}
static D nuOf(D r){D J=0;D y0=0;for(int j=1;j<6&&y0<r;j++){D y1=min(r,kv[j]);J+=(y1-y0)*(etaInv(y0)+etaInv(y1));y0=y1;}return J/r;}
static D intEta(D s){D r=0;for(int i=1;i<6;i++){D u=min(s,ke[i]);if(u>ke[i-1])r+=(u-ke[i-1])*(kv[i-1]+eta(u))/2;}if(s>.2)r+=(s-.2)*.085;return r;}
static D phiD(D d){D lo=0,hi=50;for(int k=0;k<50;k++){D m=.5*(lo+hi);if(4*intEta(m/2)<=d*d)lo=m;else hi=m;}return hi;}
static D kapOf(D r){return r*(1-exp(-1/r));}
struct Row{D eta,sig,om,lN,al[20],el[20],ga[20];};
struct Leaf{D r1;int full,m;D ph[20];Row R[2];D a1,a2,b1,b2,y0;};
static vector<Leaf>L;static FILE*F;static D num(){D v;if(fscanf(F,"%lf",&v)!=1)exit(3);return v;}
static void tree(D a,D b,D w){D a2=a+w,b2=b+w;if(b>=a2)return;D e=max(b2,1-a);if(1-a2-b2>eta(e)||e<=1./256)return;if(phiD(1-a)+phiD(1-b)<1-eta(e))return;
  char t[8];if(fscanf(F,"%7s",t)!=1)exit(3);if(t[0]=='S'){for(int i=0;i<2;i++)for(int j=0;j<2;j++)tree(a+i*w/2,b+j*w/2,w/2);return;}
  Leaf l;l.r1=num();l.full=num();l.m=num();for(int i=0;i<l.m-1;i++)l.ph[i]=num();l.ph[l.m-1]=0;for(int k=0;k<2;k++){Row&r=l.R[k];r.eta=num();r.sig=num();r.om=num();r.lN=num();for(int i=0;i<l.m;i++)r.al[i]=num();for(int i=0;i<l.m;i++)r.el[i]=num();for(int i=0;i<l.m-1;i++)r.ga[i]=num();r.ga[l.m-1]=0;}
  l.a1=a;l.a2=a2;l.b1=b;l.b2=b2;L.push_back(l);}
static const int MX=24;
struct Move{int a,b;D h;}; // play ab until H_ab <= h * its value (or a limit of D)
struct Plan{int n;D m[MX];vector<Move>mv;};
struct Play{int k;D dt,t,A,C,rho;D Dk[MX],dr,c[MX],u[MX];}; // one step of one row
struct Sim{int n;D m[MX],d[MX][MX],H[MX][MX],x[MX];vector<Play>pl[MX];bool rec;
  D S(int a,int b)const{D s=0;for(int j=0;j<n;j++)s+=m[j]*(d[a][j]*H[b][j]+d[b][j]*H[a][j]);return s;}
  void init(const Plan&p,bool r){n=p.n;rec=r;for(int i=0;i<n;i++){m[i]=p.m[i];x[i]=0;pl[i].clear();for(int j=0;j<n;j++){d[i][j]=0;H[i][j]=1;}}}
  void half(int a,int b,D dT,D*ca,D*cb){ // forced claims of D_ab += dT, exact factor; own parts returned
    for(int s=0;s<2;s++){int p=s?b:a,k=s?a:b;if(s&&a==b)break;D*c=s?cb:ca;
      for(int j=0;j<n;j++){D own=2*m[k]*d[k][j]*dT; // d(D^2)_pj own part, D rows of the partner at the middle handled by caller
        D f=exp(-own);if(c)c[j]+=H[p][j]*(1-f);H[p][j]*=f;if(j!=p)H[j][p]=H[p][j];}}}
  // one step of length dT
  void step(int a,int b,D dT){
    D ca[MX]={0},cb[MX]={0};D ta=x[a],tb=x[b];D A=0,C=0;
    D Da[MX],Db[MX]; // recorded at the middle of the step
    D s0=S(a,b);D h0=H[a][b];
    // predictor for S at the middle
    D sa[MX],sb[MX];for(int j=0;j<n;j++){sa[j]=H[a][j];sb[j]=H[b][j];}
    d[a][b]+=dT/2;if(a!=b)d[b][a]+=dT/2;half(a,b,dT/2,0,0);H[a][b]=max(0.,H[a][b]-(1-s0)*dT);H[b][a]=H[a][b];
    D sm=S(a,b);ta+=m[b]*dT/2;if(a!=b)tb+=m[a]*dT/2;else tb=ta;
    if(rec)for(int j=0;j<n;j++){A+=m[j]*d[a][j]*H[b][j];C+=m[j]*d[b][j]*H[a][j];Da[j]=d[a][j];Db[j]=d[b][j];}
    for(int j=0;j<n;j++){H[a][j]=sa[j];H[j][a]=sa[j];}for(int j=0;j<n;j++){H[b][j]=sb[j];H[j][b]=sb[j];}
    // d at the middle now: forced first half, free, forced second half
    half(a,b,dT/2,rec?ca:0,rec?cb:0);D dr=min(H[a][b],2*max(0.,1-sm)*dT);H[a][b]-=dr;H[b][a]=H[a][b];half(a,b,dT/2,rec?ca:0,rec?cb:0);
    d[a][b]+=dT/2;if(a!=b)d[b][a]+=dT/2;x[a]+=m[b]*dT;if(a!=b)x[b]+=m[a]*dT;(void)h0;
    if(rec){for(int s=0;s<2;s++){if(s&&a==b)break;Play p;p.k=s?a:b;int me=s?b:a;p.dt=m[p.k]*dT;p.t=(s?tb:ta);p.A=s?C:A;p.C=s?A:C;p.rho=1-sm;p.dr=dr;for(int j=0;j<n;j++){p.Dk[j]=(s?Da:Db)[j];p.c[j]=(s?cb:ca)[j];p.u[j]=2*p.Dk[j]*p.dt;}pl[me].push_back(p);}}}
};
static D zeta=.03,xmin=0,emax=1;
static const D RH[7]={.0005,.002,.01,.03,.05,.07,.085};
static D ratioAll(const Sim&s,int a,int b,D xm,D cur,int&ba,int&bb){ // pairs that contain a or b
  for(int t=0;t<2;t++){int p=t?b:a;if(t&&a==b)break;for(int k=0;k<s.n;k++){if(min(s.x[p],s.x[k])<xm)continue;D e=max(min(s.x[p],s.x[k]),1-max(s.x[p],s.x[k]));if(emax<1&&(e>emax||min(s.x[p],s.x[k])<.64*(1-max(s.x[p],s.x[k]))))continue;D r=(1-s.S(p,k))/eta(e);if(r<cur){cur=r;ba=p;bb=k;}}}return cur;}
static D denseRatio(const Sim&s,int k,int*which=0){D r=0;for(int i=0;i<7;i++){D Lc=1/(2*RH[i]);D z=0;for(int j=0;j<s.n;j++)z+=s.m[j]*max(0.,s.d[k][j]-Lc);z/=nuOf(RH[i]);if(z>r){r=z;if(which)*which=i;}}return r;}
struct Out{D ratio,dense,Mmax,paySl,maxS;int ba,bb;D xa,xb;};
static D Mj(const Sim&s,const Leaf&l,int a,int b,int j,D nu,D kap){ // rows a (x_a>=x_b), b
  auto cl=[&](D g){for(int i=0;i<l.m;i++)if(g>=l.ph[i])return i;return l.m-1;};
  D M=s.d[a][j]*s.H[b][j]+s.d[b][j]*s.H[a][j];D Lc=1/(2*l.r1);
  for(int k=0;k<2;k++){int p=k?b:a,o=k?a:b;const Row&r=l.R[k];D q=s.d[o][j];D uT=0,uN=0;
    for(auto&z:s.pl[p]){int i=cl(s.H[o][z.k]);if(z.k==j){D dD=z.dt/s.m[j];M+=dD*(-r.eta-r.sig*z.t+2*r.om*(z.t-z.A)-2*z.C*r.al[i]+2*r.el[i]+2*nu*r.lN+(r.ga[i]>0?r.ga[i]*log(1/max(s.H[o][j],1e-300)):0));}
      M+=r.al[i]*z.c[j]-(r.el[i]+r.ga[i]*q)*z.u[j];uT+=2*min(z.Dk[j],Lc)*z.dt;uN+=2*max(0.,z.Dk[j]-Lc)*z.dt;}
    M-=kap/2*r.om*uT*uT+r.lN*uN;}
  return M;}
static bool runPlan(const Plan&p,D st,int mode,Out&o,Sim&s,bool full){ // st: step size control
  s.init(p,full||mode>=3);o.ratio=1e9;o.dense=0;o.Mmax=-1e9;o.paySl=1e9;o.ba=o.bb=0;o.maxS=0;o.xa=o.xb=0;long cnt=0;
  for(auto&mv:p.mv){int a=mv.a,b=mv.b;if(a>=s.n||b>=s.n)continue;D h0=s.H[a][b];if(h0<1e-9)continue;D tgt=h0*mv.h;int it=0;
    while(s.H[a][b]>max(tgt,1e-12)){D S=s.S(a,b);D rate=2*(1-S);D frc=0;for(int j=0;j<s.n;j++)frc=max(frc,max(2*s.m[b]*s.d[b][j],2*s.m[a]*s.d[a][j]));
      D dT=min(st/max(rate,1e-3)*1.,st/max(frc,1e-9));dT=min(dT,.2*st/max(s.m[a],s.m[b]));dT=min(dT,40*st);
      D rem=(s.H[a][b]-tgt)/max(1e-9,rate+s.H[a][b]*2*(s.m[b]*s.d[b][b]+s.m[a]*s.d[a][a]));dT=min(dT,max(rem,1e-7)); 
      s.step(a,b,dT);if(++cnt>400000)return false;++it;
      if(mode==1||full){if(it%4==0){D r0=o.ratio;o.ratio=ratioAll(s,a,b,xmin,o.ratio,o.ba,o.bb);if(o.ratio<r0){o.xa=s.x[o.ba];o.xb=s.x[o.bb];}}}
      if(s.x[a]>1||s.x[b]>1)return false;}
    D r0=o.ratio;o.ratio=ratioAll(s,a,b,xmin,o.ratio,o.ba,o.bb);if(o.ratio<r0){o.xa=s.x[o.ba];o.xb=s.x[o.bb];}
    if(mode==2||full){o.dense=max(o.dense,denseRatio(s,a));o.dense=max(o.dense,denseRatio(s,b));}}
  return true;}
struct Chk{D dual=1e9,Mx=-1e9,pay1=1e9,pay2=1e9,row=0,coup=1e9,both=1e9,low=1e9,uNmax=0,denseMax=0,ax=1e9;long pairs=0;};
static void checkAll(const Sim&s,Chk&c){ // all statements at the final time
  for(int a=0;a<s.n;a++){ // rows
    D f=0,dint=0;for(int j=0;j<s.n;j++)f+=s.m[j]*s.H[a][j];f+=zeta*zeta;D cc=0,Cint=0;for(auto&z:s.pl[a]){dint+=(z.t-z.A)*z.dt;Cint+=2*z.C*z.dt;for(int j=0;j<s.n;j++)cc+=s.m[j]*z.c[j];
      c.low=min(c.low,(z.rho-eta(min(z.t,1-z.t))));}
    c.row=max(c.row,f+2*dint-(1-s.x[a])*(1-s.x[a]));c.row=max(c.row,fabs(cc-Cint));
    for(int i=0;i<7;i++){D Lc=1/(2*RH[i]),nu=nuOf(RH[i]),k=kapOf(RH[i]);D N=0,T2=0;for(int j=0;j<s.n;j++){D uT=0,uN=0;for(auto&z:s.pl[a]){uT+=2*min(z.Dk[j],Lc)*z.dt;uN+=2*max(0.,z.Dk[j]-Lc)*z.dt;}N+=s.m[j]*uN;T2+=s.m[j]*uT*uT;}
      if(s.x[a]>1e-6){c.pay1=min(c.pay1,2*nu*s.x[a]-N);c.uNmax=max(c.uNmax,N/(2*nu*s.x[a]));}c.pay2=min(c.pay2,dint-k/4*T2);}
    c.denseMax=max(c.denseMax,denseRatio(s,a));}
  for(int a=0;a<s.n;a++)for(int b=0;b<s.n;b++)if(s.x[a]>=s.x[b]){D S=s.S(a,b);c.both=min(c.both,phiD(1-s.x[a])+phiD(1-s.x[b])-S);
    for(auto&l:L)if(s.x[a]>=l.a1&&s.x[a]<=l.a2&&s.x[b]>=l.b1&&s.x[b]<=l.b2){D nu=nuOf(l.r1),kap=kapOf(l.r1);D sum=0;
      for(int j=0;j<s.n;j++){D M=Mj(s,l,a,b,j,nu,kap);sum+=s.m[j]*M;c.Mx=max(c.Mx,(M-l.y0)/(1+l.y0));}
      const Row&x=l.R[0],&y=l.R[1];D xa=s.x[a],xb=s.x[b];c.dual=min(c.dual,(sum+x.eta*xa+x.sig*xa*xa/2+y.eta*xb+y.sig*xb*xb/2-S)/(1+l.y0));c.pairs++;break;}}}
static mt19937_64 rg;static D U(){return uniform_real_distribution<D>(0,1)(rg);}
static void norm(Plan&p){D s=0;for(int i=0;i<p.n;i++)s+=p.m[i];for(int i=0;i<p.n;i++)p.m[i]*=(1-zeta*zeta)/s;}
static bool dense=false;
static Plan seedPlan(int n){Plan p;p.n=n;D w=U();for(int i=0;i<n;i++)p.m[i]=exp(-(w<.5?6:2)*U());
  int kind=rg()%6;if(dense&&U()<.7)kind=6+rg()%2;
  if(kind==0){int c=6+rg()%14;for(int i=0;i<c;i++)p.mv.push_back({(int)(rg()%n),(int)(rg()%n),U()<.4?0:U()});}
  else if(kind==1){ // stars: centres 0..c-1, small; leaves the rest
    int c=1+rg()%3;for(int i=0;i<c;i++)p.m[i]*=.01;for(int i=0;i<c;i++)for(int j=c;j<n;j++)if(U()<.85)p.mv.push_back({i,j,U()<.8?U()*.1:U()});for(int i=0;i<4;i++)p.mv.push_back({(int)(rg()%n),(int)(rg()%n),U()});}
  else if(kind==2){ // a near-complete star, then a new vertex plays with the centre and with the leaves
    p.m[0]*=.005;p.m[1]*=.005;p.m[2]*=.02;for(int j=3;j<n;j++)p.mv.push_back({0,j,.02*U()});p.mv.push_back({1,0,U()*.5});p.mv.push_back({2,0,U()*.5});for(int j=2;j<n;j++)if(U()<.5)p.mv.push_back({1,j,U()});p.mv.push_back({1,2,U()});}
  else if(kind==3){ // several complete stars K_i, then a and b play with them
    int c=min(3+(int)(rg()%3),n-3);for(int i=0;i<c+2;i++)p.m[i]*=.01;for(int i=0;i<c;i++)for(int j=c+2;j<n;j++)p.mv.push_back({i,j,.05*U()});for(int i=0;i<c;i++){p.mv.push_back({c,i,U()*.3});p.mv.push_back({c+1,i,U()*.3});}for(int i=0;i<3;i++)p.mv.push_back({(int)(rg()%n),(int)(rg()%n),U()});}
  else if(kind==4){ // two rows with the same big leaves
    p.m[0]*=.01;p.m[1]*=.01;for(int j=2;j<n;j++){D h=U();p.mv.push_back({0,j,h});p.mv.push_back({1,j,U()});}for(int i=0;i<4;i++)p.mv.push_back({(int)(rg()%n),(int)(rg()%n),U()});}
  else if(kind==6){ // one centre with groups of geometric size, each closed; near the end 1-S is small and D is large
    p.m[0]=1e-5;D r=.35+.4*U(),q=1;for(int j=1;j<n;j++){p.m[j]=q;q*=r;}for(int j=1;j<n;j++)p.mv.push_back({0,j,0});}
  else if(kind==7){ // centres 0 (and 1) as in 6, then tiny vertices play with the centre, then with the late (dense) leaves
    int c=1+rg()%2,t=2;D r=.35+.4*U(),q=1;for(int i=0;i<c+t;i++)p.m[i]=1e-5*(1+U());for(int j=c+t;j<n;j++){p.m[j]=q;q*=r;}
    for(int i=0;i<c;i++)for(int j=c+t;j<n;j++)p.mv.push_back({i,j,0});for(int i=c;i<c+t;i++){for(int z=0;z<c;z++)p.mv.push_back({i,z,U()<.5?0:U()});for(int j=n-1;j>=c+t;j--)if(U()<.5)p.mv.push_back({i,j,U()<.5?0:U()});}}
  else{ // a complete to one half, b to the other, dense partner
    int k=n/2;p.m[0]*=.01;p.m[1]*=.01;for(int j=2;j<n;j++)p.mv.push_back({j<k+1?0:1,j,U()*.2});p.mv.push_back({0,1,U()});for(int i=0;i<4;i++)p.mv.push_back({(int)(rg()%n),(int)(rg()%n),U()});}
  norm(p);return p;}
static void mutate(Plan&p){int c=1+rg()%2;while(c--){D w=U();
    if(w<.3&&p.mv.size()){Move&q=p.mv[rg()%p.mv.size()];D v=U();q.h=v<.15?0:v<.3?U():v<.65?min(1.,max(0.,q.h+.1*(U()-.5))):min(1.,q.h*exp(.6*(U()-.5)));}
    else if(w<.55){int i=rg()%p.n;p.m[i]*=exp((U()<.3?3:.4)*(U()-.5));norm(p);}
    else if(w<.68&&p.mv.size()<40){p.mv.insert(p.mv.begin()+rg()%(p.mv.size()+1),{(int)(rg()%p.n),(int)(rg()%p.n),U()<.4?0:U()});}
    else if(w<.78&&p.mv.size()>1)p.mv.erase(p.mv.begin()+rg()%p.mv.size());
    else if(w<.9&&p.mv.size()>1){int i=rg()%(p.mv.size()-1);swap(p.mv[i],p.mv[i+1]);}
    else if(p.mv.size()){Move&q=p.mv[rg()%p.mv.size()];if(U()<.5)q.a=rg()%p.n;else q.b=rg()%p.n;}}}
static D obj(const Plan&p,D st,int mode,Out&o,Sim&s,bool full){if(!runPlan(p,st,mode,o,s,full))return 1e9;
  if(mode==1)return o.ratio;if(mode==2)return -o.dense;
  Chk c;checkAll(s,c);if(mode==3)return -c.Mx;if(mode==5)return -c.uNmax;return c.pay2;}
static void show(const Plan&p){printf("  n=%d masses",p.n);for(int i=0;i<p.n;i++)printf(" %.5g",p.m[i]);printf("\n  moves");for(auto&q:p.mv)printf(" %d-%d:%.4g",q.a,q.b,q.h);printf("\n");}
int main(int ac,char**av){int mode=atoi(av[1]);zeta=atof(av[2]);D sec=atof(av[3]);rg.seed(atoi(av[4]));int nn=ac>5?atoi(av[5]):7;xmin=ac>6?atof(av[6]):0;dense=mode==2||mode==5;emax=ac>7?atof(av[7]):1;if(emax<1)dense=true;
  F=fopen("../pairrule/s1cert_all.txt","r");if(!F)F=fopen("s1cert_all.txt","r");if(!F)return 1;num();for(int i=0;i<10;i++)num();tree(0,0,1);fclose(F);
  for(auto&l:L){auto q=[&](const Row&r,D a,D b,int md){D v=-1e300;for(int i=0;i<=4000;i++){D x=a+(b-a)*i/4000;v=max(v,r.eta*x+r.sig*x*x/2+(md==1?eta(x):md==2?eta(1-x):0));}return v;};
    l.y0=1-max(q(l.R[0],l.a1,l.a2,0)+q(l.R[1],l.b1,l.b2,1),q(l.R[0],l.a1,l.a2,2)+q(l.R[1],l.b1,l.b2,0));}
  clock_t t0=clock();long np=0;Plan best;D bv=1e9;static Sim s;Chk C;D minr=1e9;long checked=0;
  while(clock()-t0<sec*CLOCKS_PER_SEC){Plan p=seedPlan(max(4,nn-(int)(rg()%4)));Out o;D v=obj(p,.05,mode,o,s,false);np++;int stale=0;
    while(stale<(mode<3?600:200)&&clock()-t0<sec*CLOCKS_PER_SEC){Plan q=p;mutate(q);D w=obj(q,.05,mode,o,s,false);np++;if(w<v-1e-9){if(w<v-1e-4)stale=0;v=w;p=q;}else stale++;}
    if(v>=1e8)continue; Out f;if(!runPlan(p,.01,mode,f,s,true))continue;checkAll(s,C);checked++;minr=min(minr,f.ratio);
    D w=mode==1?f.ratio:mode==2?-f.dense:v;if(w<bv){bv=w;best=p;}}
  Out f;runPlan(best,.002,mode,f,s,true);Chk B;checkAll(s,B);
  printf("mode %d zeta %g n<=%d xmin %g: plans %ld, refined %ld; best value %.5f; at step .002: ratio %.4f (x %.3f %.3f) dense %.4f\n",mode,zeta,nn,xmin,np,checked,bv,f.ratio,f.xa,f.xb,f.dense);
  auto pr=[&](const char*h,Chk&c){printf("  %s: min dual slack %.5f, max (M-y0)/(1+y0) %.5f [%ld pairs], pay1 slack %.5f (max uN/bound %.3f), pay2 slack %.6f, row1 error %.1e, rho-eta min %.5f, both slack %.4f, dense/nu max %.4f\n",h,c.dual,c.Mx,c.pairs,c.pay1,c.uNmax,c.pay2,c.row,c.low,c.both,c.denseMax);};
  pr("all refined plans, step .01",C);pr("best plan, step .002",B);show(best);}
