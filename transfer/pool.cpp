// Fluid model, K fine types, Maker plays up to L pairs of types simultaneously in each phase (rates r).
// Breaker: threats are closed; the free claims of all plays of a pool are matched so that every vertex gets exactly its demand
// (claims C_ab = s_a s_b m_a m_b W_ab, symmetric Sinkhorn scaling): "need-weighted random claims".
// POOL=0: one global pool. POOL=1: plays are pooled only if their (unordered) end levels agree up to DEL. POOL=2: no pooling (exact local rule).
// usage: pool K P L beta POOL seed time CT WMIN [HS]
#include <bits/stdc++.h>
using namespace std; typedef double D; const int KM=10,LM=4; int K,P,L,POOL; D BT,WMIN=.003,HS=.04,CT=0,DEL=.05; mt19937_64 rng;
D U(){return uniform_real_distribution<D>(0,1)(rng);} D N(){return normal_distribution<D>(0,1)(rng);}
struct Ph{int a[LM],b[LM];D r[LM];D u;}; struct G{vector<D> m;vector<Ph>p;}; struct St{D d[KM][KM],W[KM][KM];}; struct Rs{D v;int p,i,j;D a,b,xi,xj,Ui,Uj,w;D maxneed;};
D T(const St&s,const D*m,int i,int j){D t=0;for(int k=0;k<K;k++)t+=m[k]*s.d[i][k]*s.W[k][j];return t;}
D lev(const St&s,const D*m,int i){D x=0;for(int k=0;k<K;k++)x+=m[k]*s.d[i][k];return x;}
// r = pair-density rates (dd per unit time); g=dW/dt ; returns unserved demand
D rate(const St&s,const D*m,const Ph&q,const D*r,D g[KM][KM]){
  memset(g,0,sizeof(D)*KM*KM);auto add=[&](int a,int b,D x){g[a][b]-=x;if(a!=b)g[b][a]-=x;};D phi[LM];D uns=0;
  for(int l=0;l<L;l++){phi[l]=0;if(r[l]<=0)continue;int i=q.a[l],j=q.b[l];D S=T(s,m,i,j)+T(s,m,j,i);phi[l]=BT*max(0.,1-S)*r[l]*m[i]*m[j]*(i==j?.5:1.);
    auto forced=[&](int A,int B){for(int k=0;k<K;k++)add(A,k,(k==A?2:1)*BT*r[l]*m[B]*s.d[B][k]*s.W[A][k]);};forced(j,i);if(i!=j)forced(i,j);}
  bool used[LM]={0};
  for(int l=0;l<L;l++)if(phi[l]>0&&!used[l]){int mem[LM],c=0;D x1=lev(s,m,q.a[l]),y1=lev(s,m,q.b[l]);for(int t=l;t<L;t++)if(phi[t]>0&&!used[t]){bool ok=t==l||POOL==0;if(POOL==1&&t!=l){D x=lev(s,m,q.a[t]),y=lev(s,m,q.b[t]);ok=(fabs(x-x1)<DEL&&fabs(y-y1)<DEL)||(fabs(x-y1)<DEL&&fabs(y-x1)<DEL);}if(ok){used[t]=true;mem[c++]=t;}}
    if(c==1){int i=q.a[l],j=q.b[l];add(i,j,phi[l]/(m[i]*m[j]*(i==j?.5:1.)));continue;}
    D dem[KM]={0},sc[KM];D tot=0;for(int t=0;t<c;t++){dem[q.a[mem[t]]]+=phi[mem[t]];dem[q.b[mem[t]]]+=phi[mem[t]];tot+=phi[mem[t]];}
    // for POOL==1 the claims must join the two level classes
    int side[KM]={0};if(POOL==1)for(int a=0;a<K;a++){D x=lev(s,m,a);side[a]=(fabs(x-x1)<DEL?1:0)|(fabs(x-y1)<DEL?2:0);}
    auto okp=[&](int a,int b){return POOL!=1||((side[a]&1)&&(side[b]&2))||((side[a]&2)&&(side[b]&1));};
    for(int a=0;a<K;a++)sc[a]=dem[a]>0?sqrt(tot)/m[a]*.5:0;
    for(int it=0;it<60;it++){D err=0;for(int a=0;a<K;a++)if(dem[a]>0){D z=0;for(int b=0;b<K;b++)if(okp(a,b))z+=sc[b]*m[b]*s.W[a][b];z*=m[a];D cur=sc[a]*z;err=max(err,fabs(cur-dem[a])/dem[a]);D f=cur>1e-15?dem[a]/cur:1;f=min(f,1e3);sc[a]*=sqrt(f);}if(err<1e-4)break;}
    for(int a=0;a<K;a++)for(int b=a;b<K;b++)if(dem[a]>0&&dem[b]>0&&okp(a,b)){D x=sc[a]*sc[b]*s.W[a][b];/*mass density claimed per pair*/ add(a,b,x);}
    for(int a=0;a<K;a++)if(dem[a]>0){D z=0;for(int b=0;b<K;b++)if(okp(a,b))z+=sc[b]*m[b]*s.W[a][b];uns+=fabs(dem[a]-sc[a]*z*m[a]);}
  }return uns;}
void step(St&s,const D*m,const Ph&q,const D*r,D h){D g[KM][KM];rate(s,m,q,r,g);St t=s;for(int a=0;a<K;a++)for(int b=0;b<K;b++)t.W[a][b]=max(0.,s.W[a][b]+g[a][b]*h/2);auto ad=[&](St&t,D h){for(int l=0;l<L;l++)if(r[l]>0){int i=q.a[l],j=q.b[l];t.d[i][j]+=r[l]*h;if(i!=j)t.d[j][i]=t.d[i][j];}};ad(t,h/2);
  rate(t,m,q,r,g);for(int a=0;a<K;a++)for(int b=0;b<K;b++)s.W[a][b]=max(0.,s.W[a][b]+g[a][b]*h);ad(s,h);}
void eval(const St&s,const D*m,int p,Rs&B){for(int i=0;i<K;i++)for(int j=i;j<K;j++)if(s.W[i][j]>WMIN){D a=T(s,m,i,j),b=T(s,m,j,i),v=a+b;if(min(a,b)<CT)v-=2*(CT-min(a,b));if(v>B.v){B.v=v;B.p=p;B.i=i;B.j=j;B.a=a;B.b=b;B.w=s.W[i][j];B.xi=lev(s,m,i);B.xj=lev(s,m,j);B.Ui=B.Uj=0;for(int k=0;k<K;k++){B.Ui+=m[k]*s.W[i][k];B.Uj+=m[k]*s.W[j][k];}}}}
Rs sim(const G&g,D hs,bool pr=false){St s;for(int i=0;i<K;i++)for(int j=0;j<K;j++)s.d[i][j]=0,s.W[i][j]=1;Rs b;b.v=-99;const D*m=g.m.data();
  for(int p=0;p<P;p++){const Ph&q=g.p[p];D done=0;int n=0,lim=(int)(80/hs);bool alive=true;
    while(done<q.u-1e-12&&n<lim){D r[LM],mx=0;for(int l=0;l<L;l++){int i=q.a[l],j=q.b[l];D S=T(s,m,i,j)+T(s,m,j,i);bool ok=q.r[l]>1e-3&&s.W[i][j]>1e-4&&S<1;for(int t=0;t<l;t++)if((q.a[t]==i&&q.b[t]==j)||(q.a[t]==j&&q.b[t]==i))ok=false;r[l]=ok?q.r[l]/max(m[i],m[j]):0;/* level rate at the smaller side = q.r */mx=max(mx,r[l]>0?q.r[l]:0);}
      if(mx<=0){alive=false;break;}D h=min(q.u-done,hs/mx*.7);D gg[KM][KM];rate(s,m,q,r,gg);for(int a=0;a<K;a++)for(int c=0;c<K;c++)if(gg[a][c]<0&&s.W[a][c]>1e-5)h=min(h,max(.35*s.W[a][c]/-gg[a][c],1e-5));
      step(s,m,q,r,h);done+=h;n++;if(n%3==0||done>=q.u-1e-12)eval(s,m,p,b);}
    eval(s,m,p,b);
    if(pr){printf(" ");for(int l=0;l<L;l++)printf("(%d,%d)r%.2f ",q.a[l],q.b[l],q.r[l]);printf("u %.3f done %.3f x=",q.u,done);for(int a=0;a<K;a++)printf("%.3f ",lev(s,m,a));printf(" W=");for(int a=0;a<K;a++){for(int c=0;c<=a;c++)printf("%.2f ",s.W[a][c]);printf("| ");}puts("");}}
  return b;}
Ph rp(){Ph q;for(int l=0;l<L;l++){q.a[l]=rng()%K;q.b[l]=rng()%K;q.r[l]=U()<.5&&l?0:U();}q.u=U();return q;}
G rnd(){G g;g.m.resize(K);D s=0;for(auto&x:g.m){x=exp(1.5*N());s+=x;}for(auto&x:g.m)x/=s;for(int p=0;p<P;p++)g.p.push_back(rp());return g;}
G mut(G g,D s,bool st){D t=0;for(auto&x:g.m){if(U()<.7)x*=exp(s*N());x=max(x,2e-3);t+=x;}for(auto&x:g.m)x/=t;for(auto&q:g.p){if(U()<.6)q.u=min(1.5,max(0.,q.u+s*.4*N()));for(int l=0;l<L;l++)if(U()<.4&&q.r[l]>0)q.r[l]=min(1.,max(0.01,q.r[l]*exp(s*N())));}
  if(st&&U()<.4){Ph&q=g.p[rng()%P];int l=rng()%L;D r=U();if(r<.35)q.a[l]=rng()%K;else if(r<.7)q.b[l]=rng()%K;else q.r[l]=q.r[l]>0&&l?0:U();}if(st&&U()<.1)swap(g.p[rng()%P],g.p[rng()%P]);return g;}
int main(int c,char**v){K=atoi(v[1]);P=atoi(v[2]);L=atoi(v[3]);BT=atof(v[4]);POOL=atoi(v[5]);rng.seed(atoi(v[6]));D tl=atof(v[7]);CT=atof(v[8]);WMIN=atof(v[9]);if(c>10)HS=atof(v[10]);
  auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<D>(chrono::steady_clock::now()-t0).count();};vector<pair<D,G>>top;long ev=0;
  while(el()<tl){G g=rnd();D f=sim(g,HS).v,s=.5;int fail=0;while(s>.006&&el()<tl){G h=mut(g,s,s>.03);D q=sim(h,HS).v;ev++;if(q>=f){if(q>f+1e-5)fail=0;f=q;g=h;}else fail++;if(fail>150){s*=.6;fail=0;}}top.push_back({sim(g,HS/6).v,g});}
  sort(top.begin(),top.end(),[](auto&a,auto&b){return a.first>b.first;});D e=sqrt((BT-2)/BT);printf("POOL%d K %d P %d L %d beta %.3f CT %.2f evals %ld runs %zu star %.4f:",POOL,K,P,L,BT,CT,ev,top.size(),1-e);for(int i=0;i<(int)min<size_t>(6,top.size());i++)printf(" %.4f",top[i].first);puts("");
  G&g=top[0].second;Rs r=sim(g,HS/20,true);printf(" best %.5f phase %d pair (%d,%d) Ti %.3f Tj %.3f xi %.3f xj %.3f Ui %.3f Uj %.3f W %.3f m:",r.v,r.p,r.i,r.j,r.a,r.b,r.xi,r.xj,r.Ui,r.Uj,r.w);for(D x:g.m)printf(" %.4f",x);puts("");}
