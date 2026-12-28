// Abstract pairs of rows from (R1)-(R4) on a finite Omega (not coming from a game). Partner states (E,G) are chosen from the superset that the
// proof uses: E = density of a list of plays with (R2) and rho'>=h, G<=1-r', <G><=(1-<E>)^2, G_t(k(s))<=exp(-2<E_s,E_t>). f,g cut by (R4).
// rho_t=max(1-A_t-C_t,h(t)), (R2) with equality. Adversary minimises the slack of (a) / of the theorem / of the lemmas.
#include <cstdio>
#include <cmath>
#include <vector>
#include <array>
#include <random>
#include <algorithm>
#include <cstdlib>
#include <cstring>
#include <ctime>
using namespace std; typedef double D; typedef mt19937_64 RNG;
const int NA=6,NT=5; static vector<array<D,15>>T;
static D h(D x){return .5*x*(1-x);} static D L(D g){return g<=0?0:-g*log(g);}
static D Phi(const D*r,D x){return x-r[2]*(2*x-x*x)+r[5]*(2*x-x*x/sqrt(6.))-(r[0]-r[2])*(x*x/2-x*x*x/3);}
struct Seg{int k;int e;D d;}; // partner atom, partner type, length
struct Par{int n;D mu[NA];vector<pair<int,D>>ty[NT];vector<Seg>r[2];};
struct Row{int n;D x,Del,p[NA],f[NA],u[NA],W[NA][NA];D lnb[NA][NT];bool used[NA][NT];int nB;};
static const int NC=11; static const char*nm[NC]={"theorem slack 1-S-max h","(a) slack, min over lines","few ratio","hits slack","pay ratio 28<phi>D/<u,phi>^2","pay consequence slack","coup slack","Lemma cor slack","fraction of level with rho=h (max)","theorem slack, middle strip .3<=x<=.95,y>=.05","(a) slack, middle strip"};
// type E: list of (atom, amount) -> density E, rmin (weights s(1-s)), cut when rmin would exceed 1
static void mkE(const Par&P,int t,D*E,D&lev,D*rm){int n=P.n;lev=0;for(int j=0;j<n;j++)E[j]=rm[j]=0;for(auto&q:P.ty[t]){int j=q.first%n;D left=q.second;while(left>0&&lev<.999){D s=min(left,min(.01,.9995-lev));if(s<=0)break;D m=lev+s/2;D c=m*(1-m)*s/P.mu[j];if(rm[j]+c>1)break;rm[j]+=c;E[j]+=s/P.mu[j];lev+=s;left-=s;}}}
static bool build(const Par&P,D st,Row R[2]){
  int n=P.n; D E[NT][NA],lev[NT],rm[NT][NA],EE[NT][NT]; for(int t=0;t<NT;t++)mkE(P,t,E[t],lev[t],rm[t]);
  for(int a=0;a<NT;a++)for(int b=0;b<NT;b++){EE[a][b]=0;for(int j=0;j<n;j++)EE[a][b]+=P.mu[j]*E[a][j]*E[b][j];}
  for(int o=0;o<2;o++){Row&r=R[o];memset(&r,0,sizeof r);r.n=n;D H[NA],c[NA]={0},fr[NA]={0};for(int j=0;j<n;j++)H[j]=1; D hh=0;
    auto rates=[&](const D*Dn,D x,const D*Hc,int k,int e,D&A,D&C,D&rho){ // choose G greedily: large where D_a is large
      D cap[NA],bud=(1-lev[e])*(1-lev[e]);int id[NA];for(int j=0;j<n;j++){id[j]=j;cap[j]=max(0.,1-rm[e][j]);for(int t=0;t<NT;t++)if(r.used[j][t])cap[j]=min(cap[j],exp(-2*EE[t][e]));}
      sort(id,id+n,[&](int a,int b){return Dn[a]>Dn[b];});A=C=0;for(int q=0;q<n;q++){int j=id[q];D g=min(cap[j],max(0.,bud/P.mu[j]));bud-=g*P.mu[j];A+=P.mu[j]*Dn[j]*g;}
      for(int j=0;j<n;j++)C+=P.mu[j]*E[e][j]*Hc[j];rho=max(1-A-C,h(x));};
    bool stop=false;for(auto&s:P.r[o]){if(stop)break;int k=s.k%n,e=s.e%NT;D left=s.d;while(left>1e-12){D d=min(left,st);if(r.x+d>.9995){stop=true;break;}
      bool was=r.used[k][e]; r.used[k][e]=true; // a play of the same segment counts as an earlier play
      D A,C,rho,pm[NA],Hm[NA];rates(r.p,r.x,H,k,e,A,C,rho);
      for(int j=0;j<n;j++){pm[j]=r.p[j];Hm[j]=H[j]*exp(-E[e][j]*d);}pm[k]+=d/2/P.mu[k];Hm[k]-=rho*d/P.mu[k];if(Hm[k]<0){r.used[k][e]=was;break;}
      rates(pm,r.x+d/2,Hm,k,e,A,C,rho); if(H[k]*exp(-2*E[e][k]*d)-2*rho*d/P.mu[k]<0){r.used[k][e]=was;break;}
      for(int j=0;j<n;j++){H[j]-=2*E[e][j]*Hm[j]*d;if(H[j]<0)H[j]=0;r.u[j]+=2*E[e][j]*d;r.W[k][j]+=E[e][j]*d;}
      H[k]-=2*rho*d/P.mu[k];if(H[k]<0)return false;
      r.Del+=2*(r.x+d/2-A)*d;r.p[k]+=d/P.mu[k];if(1-A-C<h(r.x+d/2))hh+=d;r.x+=d;left-=d;}}
    for(int j=0;j<n;j++)r.f[j]=H[j]; r.nB=(int)(1000*(r.x>0?hh/r.x:0));}
  // (R4): g(k(t))<=exp(-2<q,E_t>)
  for(int o=0;o<2;o++){Row&a=R[o];Row&b=R[1-o];for(int e=0;e<NT;e++){D qe=0;for(int j=0;j<n;j++)qe+=P.mu[j]*b.p[j]*E[e][j];for(int k=0;k<n;k++)if(a.used[k][e])b.f[k]=min(b.f[k],exp(-2*qe));}}
  return true;}
static bool eval(const Par&P,D st,D*v,Row*out=0){Row R[2];for(int c=0;c<NC;c++)v[c]=1e9;if(!build(P,st,R))return false;int n=P.n;auto mn=[&](int c,D x){if(x<v[c])v[c]=x;};D S=0;for(int j=0;j<n;j++)S+=P.mu[j]*(R[0].p[j]*R[1].f[j]+R[1].p[j]*R[0].f[j]);
  D x=R[0].x,y=R[1].x;v[0]=1-S-max(h(x),h(y));
  for(int o=0;o<2;o++){Row&a=R[o],&b=R[1-o];D X=a.x,Y=b.x,U=0;for(int j=0;j<n;j++)U+=P.mu[j]*a.u[j];
    for(auto&t:T)mn(1,t[0]+Phi(&t[1],X)+Phi(&t[8],Y)-S); mn(3,2*X-(X*X-a.Del)/sqrt(6.)-U);
    for(int M=1;M<(1<<n);M++){D ph=0,pp=0,up=0;for(int j=0;j<n;j++)if(M>>j&1){ph+=P.mu[j];pp+=P.mu[j]*a.p[j];up+=P.mu[j]*a.u[j];}if(pp>1e-2)mn(2,ph/(.5*(1-2*X/3)*pp*pp));if(up>1e-2)mn(4,28*ph*a.Del/(up*up));}
    for(int i=1;i<30;i++){D z=.01*i,c=0;for(int j=0;j<n;j++)c+=P.mu[j]*max(0.,z*a.u[j]-7*z*z);mn(5,a.Del-c);}
    D qv=0,pl=0;for(int j=0;j<n;j++){D w=0;for(int k=0;k<n;k++)w+=2*b.f[k]*a.W[k][j];qv+=P.mu[j]*b.p[j]*w;pl+=P.mu[j]*a.p[j]*L(b.f[j]);}mn(6,pl-qv);
    D W=1-X;if((W<=.01&&Y<=.01)||(Y<=.9&&W<=Y/10))mn(7,v[0]-min(W*W/2,W/50)); mn(8,-1e-3*a.nB);}
  {D a=max(x,y),b=min(x,y);bool mid=a>=.3&&a<=.95&&b>=.05;v[9]=mid?v[0]:5+fabs(a-.6)+(b<.05?.05-b:0);v[10]=mid?v[1]:v[9];}
  if(out){out[0]=R[0];out[1]=R[1];}return true;}
static Par rnd(RNG&g){uniform_real_distribution<D>U(0,1);Par P;P.n=2+g()%(NA-1);D s=0;for(int j=0;j<P.n;j++){P.mu[j]=pow(10,-2*U(g));s+=P.mu[j];}for(int j=0;j<P.n;j++)P.mu[j]/=s;
  for(int t=0;t<NT;t++){int k=g()%5;for(int i=0;i<k;i++)P.ty[t].push_back({(int)(g()%P.n),pow(10,-1.5*U(g))});}
  for(int o=0;o<2;o++){int k=1+g()%12;for(int i=0;i<k;i++)P.r[o].push_back({(int)(g()%P.n),(int)(g()%NT),pow(10,-1.5*U(g))*.7});}return P;}
static Par mut(const Par&P,RNG&g){uniform_real_distribution<D>U(0,1);normal_distribution<D>G;Par Q=P;int r=1+g()%3;while(r--){int k=g()%9;int o=g()%2,t=g()%NT;auto&R=Q.r[o];
  if(k==0){int j=g()%Q.n;Q.mu[j]*=exp(.5*G(g));D s=0;for(int i=0;i<Q.n;i++)s+=Q.mu[i];for(int i=0;i<Q.n;i++)Q.mu[i]/=s;}
  else if(k==1&&R.size()<25)R.insert(R.begin()+g()%(R.size()+1),{(int)(g()%Q.n),(int)(g()%NT),pow(10,-1.5*U(g))*.5}); else if(k==2&&R.size()>1)R.erase(R.begin()+g()%R.size()); else if(k==3&&R.size()>1)swap(R[g()%R.size()],R[g()%R.size()]);
  else if(k==4&&Q.ty[t].size()<6)Q.ty[t].push_back({(int)(g()%Q.n),pow(10,-1.5*U(g))}); else if(k==5&&Q.ty[t].size())Q.ty[t].erase(Q.ty[t].begin()+g()%Q.ty[t].size()); else if(k==6&&Q.ty[t].size())Q.ty[t][g()%Q.ty[t].size()].second*=exp(.4*G(g));
  else if(R.size()){auto&s=R[g()%R.size()];if(k==7&&g()%2)s.e=g()%NT;else s.d*=exp((g()%2?.1:.6)*G(g));}}return Q;}
int main(int argc,char**argv){FILE*fp=fopen("../table.txt","r");while(true){array<D,15>w;bool ok=true;for(int i=0;i<15;i++)if(fscanf(fp,"%lf",&w[i])!=1){ok=false;break;}if(!ok)break;T.push_back(w);}
  RNG g(atoi(argv[1]));D secs=atof(argv[2]);int nr=atoi(argv[3]);D ST=argc>4?atof(argv[4]):.02;D W[NC],v[NC];for(D&q:W)q=1e9;
  for(int i=0;i<nr;i++){if(!eval(rnd(g),.01,v))continue;for(int c=0;c<NC;c++)W[c]=min(W[c],v[c]);}
  printf("random abstract pairs (%d): minimum of each quantity (slacks >= -1e-4 (discretisation), ratios >= 1)\n",nr);for(int c=0;c<NC;c++)printf("  %-42s % .5e\n",nm[c],W[c]);fflush(stdout);
  for(int c:{9,10}){D best=1e9;Par bp;long ev=0;clock_t t0=clock();auto el=[&]{return(clock()-t0)/(D)CLOCKS_PER_SEC;};while(el()<secs){Par P;do P=rnd(g);while(!eval(P,ST,v));D b=v[c];int stale=0;while(stale<1500&&el()<secs){Par Q=mut(P,g);ev++;if(eval(Q,ST,v)&&v[c]<b-1e-10){b=v[c];P=Q;stale=0;}else stale++;}if(b<best){best=b;bp=P;}}
    Row R[2];D f[NC];eval(bp,.001,f,R);D f2[NC];eval(bp,.004,f2);printf("adversarial %-42s coarse % .5e | step .004 % .5e, step .001 % .5e | levels %.3f %.3f, rho=h on %.2f/%.2f of the plays, atoms %d, theorem slack % .2e, (a) slack % .2e (%ld evals)\n",nm[c],best,f2[c],f[c],R[0].x,R[1].x,R[0].nB*1e-3,R[1].nB*1e-3,bp.n,f[0],f[1],ev);fflush(stdout);}
}
