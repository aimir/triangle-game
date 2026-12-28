// Independent test of rule top, from the definitions only (K recomputed from d at every step).
#include <bits/stdc++.h>
using namespace std;typedef double db;mt19937_64 G(11);db U(){return uniform_real_distribution<db>()(G);}
struct P{int n;db be;vector<db>m,a,p;vector<vector<db>>d,F;
 P(int n,db be,vector<db>m):n(n),be(be),m(m),a(n),p(n),d(n,vector<db>(n)),F(n,vector<db>(n,1)){}
 db x(int i){db s=0;for(int k=0;k<n;k++)s+=m[k]*d[i][k];return s;}
 db rho(int i,int j){db s=0;for(int k=0;k<n;k++)s+=m[k]*d[i][k]*d[k][j];return max(0.,1-be*s);}
 db Fb(int i,int j){return rho(i,j)>0&&F[i][j]>1e-12?F[i][j]:0;}
 db T(int i,int j){db s=0;for(int k=0;k<n;k++)if(d[i][k]>0)s+=m[k]*d[i][k]*Fb(k,j);return s;}
 db S(int i,int j){return T(i,j)+T(j,i);}
 db q(int i){db s=0;for(int k=0;k<n;k++)s=max(s,Fb(i,k));return s;}
 void level(int u,db c){for(int it=0;it<60&&c>1e-16;it++){db q0=q(u);if(q0<=0)return;db q1=0,cost=0;vector<int>L;for(int k=0;k<n;k++){db f=Fb(u,k);if(f>=q0-1e-13)L.push_back(k),cost+=m[u]*m[k]*rho(u,k)*(k==u?.5:1);else q1=max(q1,f);}
   db dl=min(q0-q1,c/cost);for(int k:L)F[u][k]=F[k][u]=max(0.,q0-dl);c-=dl*cost;}}
 bool play(int u,int v,db h){ // raises the faster end by h
  if(Fb(u,v)<=0)return false;db dd=h/max(m[u],m[v]);db s=S(u,v);if(x(u)<x(v))swap(u,v);db c=be*max(0.,1-s)*m[u]*m[v]*dd*(u==v?.5:1);
  if(u==v){d[u][u]+=dd;a[u]+=m[u]*dd/2;p[u]+=m[u]*dd/2;}else{d[u][v]+=dd;d[v][u]+=dd;a[u]+=m[v]*dd;p[v]+=m[u]*dd;}level(u,c);return true;}
 db maxS(){db s=0;for(int i=0;i<n;i++)for(int j=i;j<n;j++)if(Fb(i,j)>0)s=max(s,S(i,j));return s;}};
int main(){for(db be:{2.05,2.3,2.8})for(db pp:{.35,.48}){db z2=1-2/be,ep=(1-2*pp)*z2/12,s=sqrt(z2-2*ep+ep*ep),B=max(2*pp,1-.375*s);db mS=0,mq=-9;long plays=0;int cnt=0;db top=0;auto t0=clock();
  while((clock()-t0)/(db)CLOCKS_PER_SEC<8){int n=2+G()%5;vector<db>m(n);db t=0;for(auto&w:m)t+=w=pow(10,-3*U()*(G()%2));for(auto&w:m)w/=t;P g(n,be,m);db h=.004;cnt++;
   for(int r=0;r<25;r++){int u=G()%n,v=G()%n;int L=1+G()%120;for(int i=0;i<L;i++){P sv=g;if(!g.play(u,v,h))break;bool ok=true;for(int w=0;w<n;w++)if(g.x(w)>pp&&g.p[w]>ep)ok=false;if(!ok){g=sv;break;}plays++;mS=max(mS,g.maxS());for(int w=0;w<n;w++){if(g.p[w]<=ep)mq=max(mq,g.q(w)-(1-g.a[w]));top=max(top,g.x(w));}}}}
  printf("beta %.2f p %.2f eps %.4f: bound %.4f, largest S %.4f, largest q-(1-a) %.4f (step .004), highest level %.3f, %d schedules\n",be,pp,ep,B,mS,mq,top,cnt);}
 {db be=2.3;P g(7,be,{1e-10,1e-10,5e-7,5e-7,.01,.25,0.7399989998});auto go=[&](int u,int v,int w,db L,db h){while(g.x(w)<L&&g.play(u,v,h));};db h=.0005;go(4,6,4,.62,h);go(2,4,2,.6,h);go(3,4,3,.6,h);go(0,2,0,.59,h);go(1,3,1,.59,h);printf("Prop. 4 plan, beta 2.3: S_uv %.4f open %d, levels %.3f %.3f %.3f %.3f %.3f, passive part of R %.4f\n",g.S(0,1),g.Fb(0,1)>0,g.x(0),g.x(1),g.x(2),g.x(3),g.x(4),g.p[4]);}
 for(db tau:{.5,-.5}){db be=2.02,z2=1-2/be,pb=(1+tau)*z2/2;P g(3,be,{1e-7,1e-4,.9998999});auto go=[&](int u,int v,int w,db L,db h){while(g.x(w)<L&&g.play(u,v,h));};go(1,2,1,pb,1e-5);go(0,1,0,pb*.9999,1e-5);db mx=0;while(g.Fb(0,2)>0&&mx<1.02){mx=max(mx,g.S(0,2));if(!g.play(0,2,1e-4))break;}printf("Prop. 5 plan, beta 2.02, passive part %.4f = (1%+.1f) zeta^2/2: largest S_uC %.4f\n",pb,tau,mx);}}
