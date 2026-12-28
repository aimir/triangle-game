// Maker with feedback: he sees Breaker's rule and at each moment plays the pair that raises his own potential fastest.
// Maker's potential: sum over open pairs of exp((viol + mu*S)/etaM). Outer loop: random/evolved masses, prefix plan, mu, etaM, per-pair likes, step.
// usage: climb beta eta seconds seed Kmax out.txt ; environment as in hunt.cpp
#include "bsim.h"
static double env(const char*n,double d){const char*s=getenv(n);return s?atof(s):d;}
const int N=16;typedef Sim<N,REAL> SM;typedef REAL R;
struct Pol{int K;vector<db>m;vector<Play>pre;db mu,etaM,ds;vector<db>like;int steps;}; // pre: s-levels
db ms(const vector<db>&m,int A){db s=0;for(size_t i=0;i<m.size();i++)if(A>>i&1)s+=m[i];return s;}
// one episode; returns largest viol at open pair with S>=s0 (or largest S), and the open-loop plan actually played
struct Out{db v,S;Plan plan;};
static SM sim;
Out episode(const Pol&P,Par p,int OBJ,db s0){Plan P0;P0.K=P.K;P0.m=P.m;sim.init(P0,p);sim.s0=s0;sim.sm=env("SM",.05);sim.wantdual=OBJ>=2;Out o;o.plan=P0;const int K=P.K;
 auto play=[&](vector<pair<int,int>>pr,db q){db left=q;long it=0;while(left>1e-9*q&&!pr.empty()&&it++<200000){db rm=sim.rates(pr,true);if(nonfin(rm)||nonfin(sim.T)||nonfin(sim.Zt)){gBadN++;break;}db mm=0;for(auto&[a,b]:pr)mm=max(mm,(db)max(sim.m[a],sim.m[b]));rm=max(rm,p.be*mm);db dd=min(min(left,p.h/rm),p.fmax*p.h/.05*p.eta/(p.be*mm));sim.apply(pr,dd);left-=dd;size_t n=0;for(auto&x:pr)if(sim.H[x.first][x.second]>p.thr)pr[n++]=x;pr.resize(n);}};
 auto rec=[&](int A,int B,db q){if(!o.plan.p.empty()&&o.plan.p.back().A==A&&o.plan.p.back().B==B)o.plan.p.back().q+=q;else o.plan.p.push_back({A,B,q});};
 auto lst=[&](int A,int B){vector<pair<int,int>>pr;for(int i=0;i<K;i++)for(int j=i;j<K;j++)if((((A>>i&1)&&(B>>j&1))||((A>>j&1)&&(B>>i&1)))&&sim.H[i][j]>p.thr)pr.push_back({i,j});return pr;};
 for(auto&x:P.pre){db q=x.q/max(ms(P.m,x.A),ms(P.m,x.B));rec(x.A,x.B,q);play(lst(x.A,x.B),q);}
 alignas(64) R G[N][N],dF[N][N],dW[N],dS[N];const R be=p.be;
 for(int t=0;t<P.steps;t++){sim.WS();sim.note();sim.greedy();db Z=sim.Zt;if(Z<1e-30)break;
  // Maker weights
  db vm=-1e9;for(int i=0;i<K;i++)for(int j=0;j<K;j++){db s=min(1.,(db)sim.S[i][j]);G[i][j]=sim.H[i][j]>p.thr?(sim.W[i][j]-1+be*(s-s*s/2)+P.mu*s)/P.etaM:-1e9;vm=max(vm,(db)G[i][j]);}
  db sg=0;for(int i=0;i<K;i++)for(int j=0;j<K;j++){G[i][j]=G[i][j]<-1e8?0:exp(G[i][j]-vm);sg+=G[i][j];}
  // free part: dH_uv=-V_uv/Z per unit T ; effect on sum G*(dW+(be(1-S)+mu)dS)
  db Fv=0;static R g1[N][N];for(int i=0;i<K;i++)for(int j=0;j<K;j++)g1[i][j]=G[i][j]*(be*max((R)0,1-sim.S[i][j])+(R)P.mu);
  // d/dH_uv (ordered) : for pair (x,y): W_xy=sum m_k H_xk H_yk ; S_xy = sum m_k (D_xk H_yk + D_yk H_xk). L_uv = sum_y [G_uy m_v H_yv *2 + g1_uy m_v D_yv *2]
  static R L[N][N];for(int u=0;u<K;u++)for(int v=0;v<K;v++){db a=0;for(int y=0;y<K;y++)a+=G[u][y]*sim.H[y][v]+g1[u][y]*sim.D[y][v];L[u][v]=2*a*sim.m[v];}
  for(int u=0;u<K;u++)for(int v=0;v<K;v++)Fv-=L[u][v]*sim.V[u][v]/Z; // per unit of T
  // d/dD_uv: Md_uv = sum_y 2 g1_uy m_v H_yv
  db bs=-1e18;int ba=-1,bb=-1;for(int a=0;a<K;a++)for(int b=a;b<K;b++)if(sim.H[a][b]>p.thr){db T=be*max((R)0,1-sim.S[a][b])*sim.m[a]*sim.m[b]*(a==b?.5:1);db s=T*Fv;
    auto dd=[&](int u,int v){db r=0;for(int y=0;y<K;y++)r+=g1[u][y]*sim.H[y][v];return 2*r*sim.m[v];};
    s+=dd(a,b)+(a!=b?dd(b,a):0);
    auto fo=[&](int a,int b){db r=0;for(int k=0;k<K;k++){db f=be*sim.m[a]*sim.D[a][k]*sim.H[k][b];r-=f*(L[k][b]+L[b][k]);}return r;};
    s+=fo(a,b)+(a!=b?fo(b,a):0);s/=sg;s/=max(sim.m[a],sim.m[b]);s+=P.like[a*K+b];if(s>bs)bs=s,ba=a,bb=b;}
  if(ba<0)break;db q=P.ds/max(sim.m[ba],sim.m[bb]);rec(1<<ba,1<<bb,q);sim.curplay=o.plan.p.size()-1;play({{ba,bb}},q);if(sim.r.S>1)break;}
 sim.WS();sim.note();o.v=OBJ==0?sim.r.S-1:OBJ==1?sim.r.viol:OBJ==2?(sim.r.dual>-9?sim.r.dual-1:-5+sim.r.mh):OBJ==3?(sim.r.dviol>-9?sim.r.dviol:-5+sim.r.mh):sim.r.vall;o.S=sim.r.S;return o;}
int main(int c,char**v){Par p;p.be=atof(v[1]);p.eta=atof(v[2]);db sec=atof(v[3]);int seed=atoi(v[4]),KX=min(16,atoi(v[5]));string out=v[6];p.rule=100;p.pw=env("PW",30);p.gam=env("GAM",0);p.thr=env("THR",1e-3);p.th=env("TH",1);db MMIN=env("MMIN",1e-3),s0=env("S0",.5),HH=env("HH",.05);int OBJ=env("OBJ",1);
 mt19937_64 Rg(seed);auto U=[&]{return uniform_real_distribution<db>(0,1)(Rg);};auto N01=[&]{return normal_distribution<db>(0,1)(Rg);};auto I=[&](int n){return (int)(Rg()%n);};
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<db>(chrono::steady_clock::now()-t0).count();};
 auto norm=[&](vector<db>&m){for(int i=0;i<3;i++){db s=0;for(db&x:m)x=max(x,MMIN),s+=x;for(db&x:m)x/=s;}};
 auto rs=[&](int K){int A=0;while(!A)for(int i=0;i<K;i++)if(U()<1.3/K)A|=1<<i;return A;};
 auto rnd=[&]{Pol P;P.K=4+I(KX-3);for(int i=0;i<P.K;i++)P.m.push_back(U()<.5?U():exp(log(MMIN)*U()));norm(P.m);int n=I(6);for(int i=0;i<n;i++)P.pre.push_back({rs(P.K),rs(P.K),U()<.3?9:U()});P.mu=exp(log(1e-4)+U()*log(1e4));P.etaM=exp(log(1e-3)+U()*log(100));P.ds=.01+.05*U();P.like.assign(P.K*P.K,0);if(U()<.7)for(db&x:P.like)x=N01()*.05;P.steps=150;return P;};
 auto mut=[&](Pol P){int n=1+(U()<.5)+(U()<.3);while(n--){db r=U();if(r<.3){P.m[I(P.K)]*=exp(N01()*(U()<.3?1.5:.3));norm(P.m);}else if(r<.45)P.mu*=exp(N01()*.5);else if(r<.55)P.etaM*=exp(N01()*.5);else if(r<.6)P.ds=min(.1,max(.003,P.ds*exp(N01()*.3)));else if(r<.8)for(db&x:P.like)if(U()<.2)x+=N01()*.03;else if(r<.9&&!P.pre.empty()){auto&q=P.pre[I(P.pre.size())];if(U()<.5)q.q=min(9.,q.q*exp(N01()*.5));else{int&X=U()<.5?q.A:q.B;X^=1<<I(P.K);if(!X)X=rs(P.K);}}else if(r<.95&&P.pre.size()<10)P.pre.insert(P.pre.begin()+I(P.pre.size()+1),{rs(P.K),rs(P.K),U()<.3?9:U()});else if(!P.pre.empty())P.pre.erase(P.pre.begin()+I(P.pre.size()));}return P;};
 db best=-9;long ne=0;int rst=0;Par pf=p;while(el()<sec){Pol P=rnd();p.h=HH;db f=episode(P,p,OBJ,s0).v;ne++;for(int i=0;i<25;i++){Pol Q=rnd();db e=episode(Q,p,OBJ,s0).v;ne++;if(e>f)f=e,P=Q;}
  int fail=0;while(fail<200&&el()<sec){Pol Q=mut(P);db e=episode(Q,p,OBJ,s0).v;ne++;if(e>f+1e-6){pf.h=HH/4;db e2=episode(Q,pf,OBJ,s0).v;e=min(e,e2);}if(e>=f){if(e>f+3e-3*fabs(f)+1e-6)fail=0;else fail++;f=e;P=Q;}else fail++;}
  pf.h=HH/8;Out o=episode(P,pf,OBJ,s0);rst++;db ff=min(f,o.v);if(ff>best){best=ff;ofstream w(out);writeplan(w,o.plan);}
  printf("%.0fs rst %d f %.5f fine %.5f S-1 %.4f K %d mu %.4f etaM %.4f plays %zu | best %.5f evals %ld bad %ld\n",el(),rst,f,o.v,o.S-1,P.K,P.mu,P.etaM,o.plan.p.size(),best,ne,gBadN);fflush(stdout);}
}
