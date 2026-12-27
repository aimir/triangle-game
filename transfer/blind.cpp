// Fluid model with hidden block structure: K classes, each split in R equal blocks, everything invariant under the cyclic shift of blocks.
// d[i][j][s]: Maker density between block a of class i and block a+s of class j. Breaker's free claims:
//   PHI=0 exact local rule (only the played block pairs), PHI=1 blind rule (uniform over the unclaimed pairs of the class pair).
// usage: blind K R P beta PHI seed time wmin [HS]
#include <bits/stdc++.h>
using namespace std; typedef double D; const int KM=6,RM=16; int K,R,P; D BT,PHI,WMIN,HS=.03,CT=0; mt19937_64 rng;
D U(){return uniform_real_distribution<D>(0,1)(rng);} D N(){return normal_distribution<D>(0,1)(rng);}
struct G{vector<D> m;vector<int>a,b,s;vector<D>u;}; struct St{D d[KM][KM][RM],W[KM][KM][RM];};
struct Rs{D v;int p,i,j,e;D a,b,xi,xj,Ui,Uj,w;};
inline int md(int x){return ((x%R)+R)%R;}

D T(const St&s,const D*m,int i,int j,int e){D t=0;for(int k=0;k<K;k++)for(int f=0;f<R;f++)t+=m[k]/R*s.d[i][k][f]*s.W[k][j][md(e-f)];return t;}
void rate(const St&s,const D*m,int i,int j,int sh,D g[KM][KM][RM]){
  memset(g,0,sizeof(D)*KM*KM*RM);bool self=(i==j)&&md(2*sh)==0;D S=T(s,m,i,j,sh)+T(s,m,j,i,md(-sh));D fr=BT*(1-S);
  auto add=[&](int a,int b,int e,D x){g[a][b][md(e)]-=x;g[b][a][md(-e)]-=x;};
  // forced: vertex of class A (block 0) has partner of class B at block t
  auto forced=[&](int A,int B,int t){for(int k=0;k<K;k++)for(int e=0;e<R;e++){D x=BT*m[B]/R*s.d[B][k][md(e-t)]*s.W[A][k][e];add(A,k,e,x);}};
  if(i!=j){forced(i,j,sh);forced(j,i,-sh);}else{forced(i,i,sh);if(!self)forced(i,i,-sh);}
  if(PHI<1){D x=(1-PHI)*fr;if(i!=j){add(i,j,sh,x);}else{g[i][i][md(sh)]-=x;if(!self)g[i][i][md(-sh)]-=x;}}
  if(PHI>0){D w=(i==j&&!self)?2./R:1./R,avg=0;for(int e=0;e<R;e++)avg+=s.W[i][j][e]/R;if(avg>1e-9)for(int e=0;e<R;e++){D x=PHI*fr*w*s.W[i][j][e]/avg;g[i][j][e]-=x;if(i!=j)g[j][i][md(-e)]-=x;}}
}
void addd(St&t,int i,int j,int sh,D h){if(i!=j){t.d[i][j][md(sh)]+=h;t.d[j][i][md(-sh)]+=h;}else{t.d[i][i][md(sh)]+=h;if(md(2*sh))t.d[i][i][md(-sh)]+=h;}}
void app(St&t,const St&s,D g[KM][KM][RM],D h){for(int a=0;a<K;a++)for(int b=0;b<K;b++)for(int e=0;e<R;e++)t.W[a][b][e]=max(0.,s.W[a][b][e]+g[a][b][e]*h);}
void step(St&s,const D*m,int i,int j,int sh,D h){static D g[KM][KM][RM];rate(s,m,i,j,sh,g);St t=s;app(t,s,g,h/2);addd(t,i,j,sh,h/2);rate(t,m,i,j,sh,g);app(s,s,g,h);addd(s,i,j,sh,h);}
void eval(const St&s,const D*m,int p,Rs&best){for(int i=0;i<K;i++)for(int j=i;j<K;j++)for(int e=0;e<R;e++)if(s.W[i][j][e]>=WMIN){D a=T(s,m,i,j,e),b=T(s,m,j,i,md(-e));D v=a+b;if(min(a,b)<CT)v-=2*(CT-min(a,b));if(v>best.v){best.v=v;best.p=p;best.i=i;best.j=j;best.e=e;best.a=a;best.b=b;best.w=s.W[i][j][e];
   best.xi=best.xj=best.Ui=best.Uj=0;for(int k=0;k<K;k++)for(int f=0;f<R;f++){best.xi+=m[k]/R*s.d[i][k][f];best.xj+=m[k]/R*s.d[j][k][f];best.Ui+=m[k]/R*s.W[i][k][f];best.Uj+=m[k]/R*s.W[j][k][f];}}}}
Rs sim(const G&g,D hs,bool pr=false){St s;for(int i=0;i<K;i++)for(int j=0;j<K;j++)for(int e=0;e<R;e++)s.d[i][j][e]=0,s.W[i][j][e]=1;Rs b;b.v=-99;const D*m=g.m.data();
  for(int p=0;p<P;p++){int i=g.a[p],j=g.b[p],sh=g.s[p];D lev=max(m[i],m[j])/R;if(i==j&&md(2*sh))lev*=2;D tot=g.u[p]/lev,done=0;int n=0,lim=(int)(60/hs);
    while(done<tot-1e-12&&n<lim){D S=T(s,m,i,j,sh)+T(s,m,j,i,md(-sh));if(s.W[i][j][sh]<=1e-4||S>=1)break;D avg=0;for(int e=0;e<R;e++)avg+=s.W[i][j][e]/R;
      D h=min(tot-done,hs*.7/lev);D rt=BT*(1-S)*((1-PHI)+PHI*2./R/max(avg,1e-9)*s.W[i][j][sh]);if(rt*h>.3*s.W[i][j][sh])h=max(.3*s.W[i][j][sh]/rt,1e-5);
      step(s,m,i,j,sh,h);done+=h;n++;if(n%3==0||done>=tot-1e-12)eval(s,m,p,b);}
    eval(s,m,p,b);
    if(pr){printf(" (%d,%d,+%d) u=%.3f done %.3f x=",i,j,sh,g.u[p],done*lev);for(int a=0;a<K;a++){D x=0;for(int k=0;k<K;k++)for(int f=0;f<R;f++)x+=m[k]/R*s.d[a][k][f];printf("%.3f ",x);}printf(" W=");for(int a=0;a<K;a++){for(int c=0;c<=a;c++){D q=0;for(int e=0;e<R;e++)q+=s.W[a][c][e]/R;printf("%.2f(%.2f) ",q,s.W[a][c][0]);}printf("| ");}puts("");}}
  return b;}
G rnd(){G g;g.m.resize(K);D s=0;for(auto&x:g.m){x=exp(1.5*N());s+=x;}for(auto&x:g.m)x/=s;for(int p=0;p<P;p++){g.a.push_back(rng()%K);g.b.push_back(rng()%K);g.s.push_back(rng()%R);g.u.push_back(U()*.7);}return g;}
G mut(G g,D s,bool st){D t=0;for(auto&x:g.m){x*=exp(s*N());x=max(x,2e-3);t+=x;}for(auto&x:g.m)x/=t;for(auto&x:g.u)x=min(1.,max(0.,x+s*.4*N()));
  if(st&&U()<.35){int p=rng()%P;D r=U();if(r<.35)g.a[p]=rng()%K;else if(r<.7)g.b[p]=rng()%K;else g.s[p]=rng()%R;}if(st&&U()<.1){int p=rng()%P,q=rng()%P;swap(g.a[p],g.a[q]);swap(g.b[p],g.b[q]);swap(g.u[p],g.u[q]);swap(g.s[p],g.s[q]);}return g;}
int main(int c,char**v){K=atoi(v[1]);R=atoi(v[2]);P=atoi(v[3]);BT=atof(v[4]);PHI=atof(v[5]);rng.seed(atoi(v[6]));D tl=atof(v[7]);WMIN=atof(v[8]);if(c>9)CT=atof(v[9]);if(c>10)HS=atof(v[10]);
  auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<D>(chrono::steady_clock::now()-t0).count();};vector<pair<D,G>>top;long ev=0;
  while(el()<tl){G g=rnd();D f=sim(g,HS).v,s=.5;int fail=0;while(s>.01&&el()<tl){G h=mut(g,s,s>.04);D q=sim(h,HS).v;ev++;if(q>=f){if(q>f+1e-5)fail=0;f=q;g=h;}else fail++;if(fail>80){s*=.6;fail=0;}}top.push_back({sim(g,HS/6).v,g});}
  sort(top.begin(),top.end(),[](auto&a,auto&b){return a.first>b.first;});D e=sqrt((BT-2)/BT);printf("K %d R %d P %d beta %.3f PHI %.2f CT %.2f evals %ld runs %zu star %.4f:",K,R,P,BT,PHI,CT,ev,top.size(),1-e);for(int i=0;i<(int)min<size_t>(5,top.size());i++)printf(" %.4f",top[i].first);puts("");
  G&g=top[0].second;Rs r=sim(g,HS/20,true);printf(" best %.5f phase %d pair (%d,%d,+%d) Ti %.3f Tj %.3f xi %.3f xj %.3f Ui %.3f Uj %.3f W %.3f m:",r.v,r.p,r.i,r.j,r.e,r.a,r.b,r.xi,r.xj,r.Ui,r.Uj,r.w);for(D x:g.m)printf(" %.4f",x);puts("");}
