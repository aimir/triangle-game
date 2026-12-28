// Group picture with the pair rule at beta=2 (dummy group optional): simulate Maker plans, check Fact 1, all lemmas, (a), and the theorem.
// D[i][j] density, H[i][j] open share (symmetric). Play (i,j,delta): D_ij+=delta. Free: dH_ij=-2(1-S_ij)delta. Forced: row i closes (i,l) at rate 2 D_jl H_il mu_j delta, row j closes (j,l) at 2 D_il H_jl mu_i delta.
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
const int MG=7; const int NC=12;
static vector<array<D,15>>T;
static const char*names[NC]={"theorem: (1-S-max h)-min(1e-5,w^2/2,w/50)","theorem ratio (1-S-max h)/min(w,1/8)","Fact1 slack","few: <phi>/(1/2(1-2x/3)<p,phi>^2)","hits: slack of <u>","S<=sqrt6(..) slack","pay: 28<phi>D/<u,phi>^2","pay cons.: slack","coup slack","R4 / pair: exp(-2<Di,Dj>)-H","(a): min over lines y0+Phi+Phi-S","cor(simple form) slack"};
struct Plan{int m;bool dummy;D mu[MG];struct P{int i,j;D d;};vector<P>p;};
struct Res{D v[NC];};
static D h(D x){return .5*x*(1-x);} static D L(D g){return g<=0?0:-g*log(g);}
static D Phi(const D*r,D x){return x-r[2]*(2*x-x*x)+r[5]*(2*x-x*x/sqrt(6.))-(r[0]-r[2])*(x*x/2-x*x*x/3);}
struct St{int m;D mu[MG],Dn[MG][MG],H[MG][MG],W[MG][MG][MG],Del[MG],x[MG];};
static D S(const St&s,int i,int j){D r=0;for(int l=0;l<s.m;l++)r+=s.mu[l]*(s.Dn[i][l]*s.H[j][l]+s.Dn[j][l]*s.H[i][l]);return r;}
static void deriv(const St&s,int i,int j,St&d){ // derivative with respect to delta
  int m=s.m; memset(d.H,0,sizeof d.H);memset(d.W,0,sizeof d.W);memset(d.Del,0,sizeof d.Del);
  D fr=2*(1-S(s,i,j)); 
  auto row=[&](int a,int k){ // vertex of group a plays with group k: level rate mu_k
    for(int l=0;l<m;l++){D c=2*s.Dn[k][l]*s.H[a][l]*s.mu[k]; d.H[a][l]-=c; d.H[l][a]-=c; d.W[a][k][l]+=s.Dn[k][l]*s.mu[k];}
    D A=0;for(int l=0;l<m;l++)A+=s.mu[l]*s.Dn[a][l]*s.H[k][l]; d.Del[a]+=2*(s.x[a]-A)*s.mu[k];};
  row(i,j); if(i!=j)row(j,i);
  d.H[i][j]-=fr; if(i!=j)d.H[j][i]-=fr;   // for i==j the two contributions of row() to H[a][a] are the two ends of the pair
}
static void adv(St&s,const St&d,int i,int j,D e){int m=s.m;for(int a=0;a<m;a++){for(int b=0;b<m;b++){s.H[a][b]+=e*d.H[a][b];if(s.H[a][b]<0)s.H[a][b]=0;for(int l=0;l<m;l++)s.W[a][b][l]+=e*d.W[a][b][l];}s.Del[a]+=e*d.Del[a];}
  s.Dn[i][j]+=e;s.x[i]+=s.mu[j]*e; if(i!=j){s.Dn[j][i]+=e;s.x[j]+=s.mu[i]*e;}}
static void check(const St&s,Res&R,const vector<int>&act){
  int m=s.m; D u[MG][MG];
  auto mn=[&](int c,D v){if(v<R.v[c])R.v[c]=v;};
  for(int a:act){ D x=s.x[a],f=0,U=0; for(int l=0;l<m;l++){u[a][l]=0;for(int k=0;k<m;k++)u[a][l]+=2*s.W[a][k][l];U+=s.mu[l]*u[a][l];f+=s.mu[l]*s.H[a][l];}
    mn(2,(1-x)*(1-x)-s.Del[a]-f); mn(4,2*x-(x*x-s.Del[a])/sqrt(6.)-U);
    for(int M=1;M<(1<<m);M++){D ph=0,pp=0,up=0;for(int l=0;l<m;l++)if(M>>l&1){ph+=s.mu[l];pp+=s.mu[l]*s.Dn[a][l];up+=s.mu[l]*u[a][l];}
      if(pp>1e-3)mn(3,ph/(.5*(1-2*x/3)*pp*pp)); if(up>1e-3)mn(6,28*ph*s.Del[a]/(up*up));}
    for(int b=0;b<m;b++){D ph=0,pp=0,up=0;for(int l=0;l<m;l++){D q=s.H[b][l];ph+=s.mu[l]*q;pp+=s.mu[l]*q*s.Dn[a][l];up+=s.mu[l]*q*u[a][l];}
      if(pp>1e-3)mn(3,ph/(.5*(1-2*x/3)*pp*pp)); if(up>1e-3)mn(6,28*ph*s.Del[a]/(up*up));}
    for(D z:{.01,.03,.06,.1,.15,.25}){D c=0;for(int l=0;l<m;l++)c+=s.mu[l]*max(0.,z*u[a][l]-7*z*z);mn(7,s.Del[a]-c);}
  }
  for(int a:act)for(int b=0;b<m;b++){ if(s.x[a]>1||s.x[b]>1)continue;
    D x=s.x[a],y=s.x[b],s0=S(s,a,b),w=1-max(x,y),H=max(h(x),h(y));
    mn(0,1-s0-H-min(1e-5,min(w*w/2,w/50))); if(w>1e-3&&max(x,y)>.05)mn(1,(1-s0-H)/min(w,.125)); mn(5,sqrt(6.)*(2-x-y)-s0);
    for(int o=0;o<2;o++){int A=o?b:a,B=o?a:b;D X=s.x[A],Y=s.x[B]; D qv=0,pl=0,dd=0;
      for(int l=0;l<m;l++){D v=0;for(int k=0;k<m;k++)v+=2*s.H[B][k]*s.W[A][k][l]; qv+=s.mu[l]*s.Dn[B][l]*v; pl+=s.mu[l]*s.Dn[A][l]*L(s.H[B][l]); dd+=s.mu[l]*s.Dn[A][l]*s.Dn[B][l];}
      mn(8,pl-qv); mn(9,exp(-2*dd)-s.H[A][B]);
      for(auto&t:T)mn(10,t[0]+Phi(&t[1],X)+Phi(&t[8],Y)-s0);
      D W=1-X; if((W<=.01&&Y<=.01)||(Y<=.9&&W<=Y/10))mn(11,1-s0-H-min(W*W/2,W/50));}
  }
}
static Res run(const Plan&P,D step,int every,St*fin=0){
  St s;memset(&s,0,sizeof s);s.m=P.m;D sum=0;for(int i=0;i<P.m;i++){s.mu[i]=P.mu[i];sum+=P.mu[i];for(int j=0;j<P.m;j++)s.H[i][j]=1;}
  for(int i=0;i<P.m;i++)s.mu[i]/=sum; Res R;for(D&v:R.v)v=1e9; St d,mid; int cnt=0; vector<int>act;
  int last=P.dummy?P.m-1:P.m; // last group = dummy, never played
  for(auto&q:P.p){ int i=q.i%last,j=q.j%last; D rem=q.d; D mm=max(s.mu[i],s.mu[j]); if(mm<1e-12)continue;
    while(rem>0){ D e=min(rem,step/max(mm,1e-9)); 
      deriv(s,i,j,d); if(s.H[i][j]<=1e-7)break; D rate=-d.H[i][j]; if(rate*e>s.H[i][j])e=s.H[i][j]/rate; 
      if(max(s.x[i]+s.mu[j]*e,s.x[j]+s.mu[i]*e)>.9999)break;
      mid=s; adv(mid,d,i,j,e/2); deriv(mid,i,j,d); adv(s,d,i,j,e); rem-=e; if(e<1e-12)break;
      if(++cnt%every==0){act={i};if(j!=i)act.push_back(j);check(s,R,act);} }
    act={i};if(j!=i)act.push_back(j);check(s,R,act);
  }
  act.clear();for(int i=0;i<P.m;i++)act.push_back(i);check(s,R,act); if(fin)*fin=s; return R;}
static Plan rnd(RNG&g,int m){uniform_real_distribution<D>U(0,1);Plan P;P.m=m;P.dummy=g()%2;for(int i=0;i<m;i++){int k=g()%4;P.mu[i]=k==0?1e-6:k==1?pow(10,-2*U(g)):U(g);}P.mu[g()%m]=1;
  int n=3+g()%30;for(int i=0;i<n;i++)P.p.push_back({(int)(g()%m),(int)(g()%m),pow(10,-2*U(g))*2});return P;}
static Plan mut(const Plan&P,RNG&g){uniform_real_distribution<D>U(0,1);normal_distribution<D>G;Plan Q=P;int r=1+g()%3;while(r--){int k=g()%8;int n=Q.p.size();
  if(k==0)Q.mu[g()%Q.m]*=exp(G(g)*.5); else if(k==1&&n<60)Q.p.insert(Q.p.begin()+g()%(n+1),{(int)(g()%Q.m),(int)(g()%Q.m),pow(10,-2*U(g))*2}); else if(k==2&&n>2)Q.p.erase(Q.p.begin()+g()%n);
  else if(k==3&&n>1)swap(Q.p[g()%n],Q.p[g()%n]); else if(k==4&&n<50){int a=g()%n,b=min(n,a+1+(int)(g()%4));vector<Plan::P>c(Q.p.begin()+a,Q.p.begin()+b);for(auto&z:c)z.d*=.5+U(g);Q.p.insert(Q.p.begin()+b,c.begin(),c.end());} else Q.p[g()%n].d*=exp(G(g)*(g()%2?.1:.7));}
  return Q;}
int main(int argc,char**argv){
  FILE*fp=fopen("../table.txt","r");while(true){array<D,15>w;bool ok=true;for(int i=0;i<15;i++)if(fscanf(fp,"%lf",&w[i])!=1){ok=false;break;} if(!ok)break;T.push_back(w);}
  int seed=atoi(argv[1]);D secs=atof(argv[2]);RNG g(seed);uniform_real_distribution<D>U(0,1);
  // phase 1: random plans
  Res W;for(D&v:W.v)v=1e9; int nr=atoi(argv[3]); for(int i=0;i<nr;i++){Plan P=rnd(g,3+g()%4);Res r=run(P,2e-3,5);for(int c=0;c<NC;c++)W.v[c]=min(W.v[c],r.v[c]);}
  printf("random plans (%d), step 2e-3: minimum of each quantity (first-order quantities should be >= -1e-6; ratios >= 1)\n",nr);for(int c=0;c<NC;c++)printf("  %-48s % .6e\n",names[c],W.v[c]);fflush(stdout);
  // phase 2: adversarial, one objective at a time
  int obj[]={1,10,3,6,4,8,5,7};
  for(int c:obj){ D bestall=1e9;Plan bp; clock_t t0=clock(); long ev=0; while((clock()-t0)/(D)CLOCKS_PER_SEC<secs){ Plan P=rnd(g,3+g()%3); D v=run(P,4e-3,3).v[c]; int stale=0; D tmp=.02*fabs(v);
      while(stale<400&&(clock()-t0)/(D)CLOCKS_PER_SEC<secs){Plan Q=mut(P,g);D q=run(Q,4e-3,3).v[c];ev++; if(q<v-1e-9){P=Q;v=q;stale=0;}else stale++;} (void)tmp;
      if(v<bestall){bestall=v;bp=P;} }
    St f;Res fine=run(bp,2.5e-4,2,&f); printf("adversarial %-48s min % .6e (%ld evals); fine step: % .6e",names[c],bestall,ev,fine.v[c]); printf(" | m=%d dummy=%d levels:",bp.m,bp.dummy);for(int i=0;i<bp.m;i++)printf(" %.3f(mass %.1e)",f.x[i],f.mu[i]);printf("; theorem slack % .3e, (a) slack % .3e\n",fine.v[0],fine.v[10]);fflush(stdout);}
}
