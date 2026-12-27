// Pessimistic class-level model: W = true unclaimed fraction, F = survival under the random free claims only (F>=W).
// Threats are computed with F (hidden structure may make every forced claim miss the relevant neighbourhoods).
// Play (i,j), realisation th in [0,1]: forced claims are th*(threat), free claims 1-th*S, all uniform over the unclaimed pairs of (i,j).
// EXCESS MODEL (excess.cpp): as pess.cpp, but the final pair is a typical one, so its threats are counted with the true fraction W.
// usage: pess K P beta seed time CT [WMIN HS TH0]   TH0=1: only th=1
#include <bits/stdc++.h>
using namespace std; typedef double D; const int KM=10; int K,P,ONE=0; D BT,WMIN=.003,HS=.03,CT=0; mt19937_64 rng;
D U(){return uniform_real_distribution<D>(0,1)(rng);} D N(){return normal_distribution<D>(0,1)(rng);}
struct G{vector<D> m;vector<int>a,b;vector<D>u,th;}; struct St{D d[KM][KM],W[KM][KM],F[KM][KM];}; struct Rs{D v;int p,i,j;D a,b,xi,xj,Ui,Uj,w,f;};
D T(const St&s,const D*m,int i,int j){D t=0;for(int k=0;k<K;k++)if(s.W[k][j]>WMIN)t+=m[k]*s.d[i][k]*s.F[k][j];return t;}
void rate(const St&s,const D*m,int i,int j,D th,D g[KM][KM],D&fr){memset(g,0,sizeof(D)*KM*KM);D S=T(s,m,i,j)+T(s,m,j,i);fr=BT*(1-th*S);auto add=[&](int a,int b,D x){g[a][b]-=x;if(a!=b)g[b][a]-=x;};
  auto forced=[&](int A,int B){for(int k=0;k<K;k++)if(s.W[A][k]>WMIN)add(A,k,(k==A?2:1)*BT*th*m[B]*s.d[B][k]*s.F[A][k]);};forced(j,i);if(i!=j)forced(i,j);}
void step(St&s,const D*m,int i,int j,D th,D h){D g[KM][KM],fr;rate(s,m,i,j,th,g,fr);St t=s;auto ap=[&](St&t,const St&s,D h){for(int a=0;a<K;a++)for(int b=0;b<K;b++)t.W[a][b]=max(0.,s.W[a][b]+g[a][b]*h);D w0=t.W[i][j];D c=min(w0,fr*h);D r=w0>1e-9?1-c/w0:0;t.W[i][j]=t.W[j][i]=w0-c;t.F[i][j]=t.F[j][i]=s.F[i][j]*r;};
  ap(t,s,h/2);t.d[i][j]+=h/2;if(i!=j)t.d[j][i]=t.d[i][j];rate(t,m,i,j,th,g,fr);St u=s;ap(u,s,h);s=u;s.d[i][j]+=h;if(i!=j)s.d[j][i]=s.d[i][j];}
D TW(const St&s,const D*m,int i,int j){D t=0;for(int k=0;k<K;k++)t+=m[k]*s.d[i][k]*s.W[k][j];return t;}
D MM=getenv("MM")?atof(getenv("MM")):0;
void eval(const St&s,const D*m,int p,Rs&B){for(int i=0;i<K;i++)for(int j=i;j<K;j++)if(s.W[i][j]>WMIN){D a=TW(s,m,i,j),b=TW(s,m,j,i),v=a+b;if(min(a,b)<CT)v-=2*(CT-min(a,b));if(min(m[i],m[j])<MM)v-=1-min(m[i],m[j])/MM;if(v>B.v){B.v=v;B.p=p;B.i=i;B.j=j;B.a=a;B.b=b;B.w=s.W[i][j];B.f=s.F[i][j];B.xi=B.xj=B.Ui=B.Uj=0;for(int k=0;k<K;k++){B.xi+=m[k]*s.d[i][k];B.xj+=m[k]*s.d[j][k];B.Ui+=m[k]*s.W[i][k];B.Uj+=m[k]*s.W[j][k];}}}}
Rs sim(const G&g,D hs,bool pr=false){St s;for(int i=0;i<K;i++)for(int j=0;j<K;j++)s.d[i][j]=0,s.W[i][j]=s.F[i][j]=1;Rs b;b.v=-99;const D*m=g.m.data();
  for(int p=0;p<P;p++){int i=g.a[p],j=g.b[p];D th=ONE?1:g.th[p],lev=max(m[i],m[j]),tot=g.u[p]/lev,done=0;int n=0,lim=(int)(60/hs);
    while(done<tot-1e-12&&n<lim){D S=T(s,m,i,j)+T(s,m,j,i);if(s.W[i][j]<=WMIN||S>=1)break;D h=min(tot-done,hs*.7/lev),rt=BT*(1-th*S);if(rt*h>.3*s.W[i][j])h=max(.3*s.W[i][j]/rt,1e-5);
      step(s,m,i,j,th,h);done+=h;n++;if(n%3==0||done>=tot-1e-12)eval(s,m,p,b);}
    eval(s,m,p,b);
    if(pr){printf(" (%d,%d) th=%.2f done %.3f x=",i,j,th,done*lev);for(int a=0;a<K;a++){D x=0;for(int k=0;k<K;k++)x+=m[k]*s.d[a][k];printf("%.3f ",x);}printf(" W/F=");for(int a=0;a<K;a++){for(int c=0;c<=a;c++)printf("%.2f/%.2f ",s.W[a][c],s.F[a][c]);printf("| ");}puts("");}}
  return b;}
G rnd(){G g;g.m.resize(K);D s=0;for(auto&x:g.m){x=exp(1.5*N());s+=x;}for(auto&x:g.m)x/=s;for(int p=0;p<P;p++){g.a.push_back(rng()%K);g.b.push_back(rng()%K);g.u.push_back(U()*.7);g.th.push_back(U()<.3?0:1);}return g;}
G mut(G g,D s,bool st){D t=0;for(auto&x:g.m){x*=exp(s*N());x=max(x,1e-3);t+=x;}for(auto&x:g.m)x/=t;for(auto&x:g.u)x=min(1.,max(0.,x+s*.4*N()));
  if(st&&U()<.35){int p=rng()%P;D r=U();if(r<.4)g.a[p]=rng()%K;else if(r<.8)g.b[p]=rng()%K;else g.th[p]=U()<.5?1-g.th[p]:U();}if(st&&U()<.1){int p=rng()%P,q=rng()%P;swap(g.a[p],g.a[q]);swap(g.b[p],g.b[q]);swap(g.u[p],g.u[q]);swap(g.th[p],g.th[q]);}return g;}
int main(int c,char**v){K=atoi(v[1]);P=atoi(v[2]);BT=atof(v[3]);rng.seed(atoi(v[4]));D tl=atof(v[5]);CT=atof(v[6]);if(c>7)WMIN=atof(v[7]);if(c>8)HS=atof(v[8]);if(c>9)ONE=atoi(v[9]);
  auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<D>(chrono::steady_clock::now()-t0).count();};vector<pair<D,G>>top;long ev=0;
  while(el()<tl){G g=rnd();D f=sim(g,HS).v,s=.5;int fail=0;while(s>.004&&el()<tl){G h=mut(g,s,s>.04);D q=sim(h,HS).v;ev++;if(q>=f){if(q>f+1e-6)fail=0;f=q;g=h;}else fail++;if(fail>120){s*=.6;fail=0;}}top.push_back({sim(g,HS/8).v,g});}
  sort(top.begin(),top.end(),[](auto&a,auto&b){return a.first>b.first;});D e=sqrt((BT-2)/BT);printf("PESS K %d P %d beta %.3f CT %.2f one %d evals %ld runs %zu star %.4f:",K,P,BT,CT,ONE,ev,top.size(),1-e);for(int i=0;i<(int)min<size_t>(5,top.size());i++)printf(" %.4f",top[i].first);puts("");
  G&g=top[0].second;Rs r=sim(g,HS/40,true);printf(" best %.5f phase %d pair (%d,%d) Ti %.3f Tj %.3f xi %.3f xj %.3f Ui %.3f Uj %.3f W %.3f F %.3f m:",r.v,r.p,r.i,r.j,r.a,r.b,r.xi,r.xj,r.Ui,r.Uj,r.w,r.f);for(D x:g.m)printf(" %.4f",x);puts("");}
