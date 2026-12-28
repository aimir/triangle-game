// For ONE fixed plan: how well could a Breaker do who knows the whole plan? The free claims get weights V_uv^pw * H_uv * exp(th[part][uv]);
// every play is cut in CUT parts, th is found by local search. Minimises the largest S at an open pair (or the largest viol with OBJ=1, S>=S0).
// usage: answer plan beta eta seconds seed      environment: TH PW CUT OBJ S0 SM HH
#include "bsim.h"
static double env(const char*n,double d){const char*s=getenv(n);return s?atof(s):d;}
const int N=16;typedef Sim<N,REAL> SM;static SM sim;static vector<array<array<REAL,N>,N>> bias;static int CUT=2;static bool useV=true;
static void al(SM&s){s.greedy();int t=min((int)bias.size()-1,s.curplay*CUT+min(CUT-1,(int)(s.curfrac*CUT)));auto&B=bias[t];const int K=s.K;REAL z=0;
 for(int u=0;u<K;u++){REAL q=0;for(int v=0;v<K;v++){REAL x=useV?s.V[u][v]:(s.H[u][v]>1e-9?s.H[u][v]:0);x*=B[u][v];s.V[u][v]=x;q+=x*s.m[v];}z+=q*s.m[u];}s.Zt=z/2;}
int main(int c,char**v){ifstream f(v[1]);Plan P=readplan(f);Par p;p.be=atof(v[2]);p.eta=atof(v[3]);db sec=atof(v[4]);mt19937_64 R(atoi(v[5]));p.th=env("TH",1);p.pw=env("PW",30);CUT=env("CUT",2);int OBJ=env("OBJ",0);sim.s0=env("S0",.5);sim.sm=env("SM",.05);sim.wantdual=OBJ>=2;db HH=env("HH",.05);
 auto val=[&](const Res&r){return r.bad?1e3:OBJ==0?r.S-1:OBJ==1?r.viol:OBJ==2?r.dual-1:r.dviol;};auto U=[&]{return uniform_real_distribution<db>(0,1)(R);};auto N01=[&]{return normal_distribution<db>(0,1)(R);};
 int n=P.p.size()*CUT;for(int st=0;st<2;st++){ // start from the greedy rule, and from "all pairs alike"
  useV=st==0;bias.assign(n,{});for(auto&B:bias)for(auto&r:B)r.fill(1);sim.alloc=al;auto ev=[&](db h){p.h=h;return val(sim.run(P,p));};db f=ev(HH),f0=f;long ne=0;auto t0=chrono::steady_clock::now();
  while(chrono::duration<db>(chrono::steady_clock::now()-t0).count()<sec/2){auto old=bias;int k=1+(int)(U()*4);db sg=U()<.5?.5:3;while(k--){int t=R()%n;int mode=R()%3;int u=R()%P.K,w=R()%P.K;db g=exp(sg*N01());if(mode==0)bias[t][u][w]*=g,bias[t][w][u]=bias[t][u][w];else if(mode==1){for(int j=0;j<P.K;j++)bias[t][u][j]*=g,bias[t][j][u]=bias[t][u][j];}else{for(int tt=t;tt<n;tt++)bias[tt][u][w]*=g,bias[tt][w][u]=bias[tt][u][w];}
    for(auto&r:bias[t])for(auto&x:r)x=min((REAL)1e6,max((REAL)1e-6,x));}
   db e=ev(HH);ne++;if(e<=f)f=e;else bias=old;}
  printf("start %s: %.5f -> %.5f (steps/4: %.5f, steps/16: %.5f) evals %ld\n",st==0?"greedy":"uniform",f0,f,ev(HH/4),ev(HH/16),ne);fflush(stdout);}
}
