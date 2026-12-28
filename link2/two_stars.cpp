// Own fluid test of Theorem 5(c). Two stars, K cells, plan = phases (star, leaf cell, amount, partition of the cells into Breaker's classes).
// Claims of a star are uniform in the class of the leaf; what an exhausted class cannot take goes to the other open cells of the star.
// memory=1: partitions are only refined; memory=0 (control): any partition in any phase. Random restarts + climbing.
#include <bits/stdc++.h>
using namespace std;typedef double db;mt19937_64 G(3);db U(){return uniform_real_distribution<db>()(G);}
struct Ph{int a,k;db amt;int cl[6];};struct Pl{int K;db m[6];vector<Ph>P;};
db eval(const Pl&s,db be,bool mem,db h){int K=s.K;db p[2][6],d[2][6]={},x[2]={},M=0,best=0;for(int i=0;i<K;i++)p[0][i]=p[1][i]=1,M+=s.m[i];int cur[6]={};
 for(auto&f:s.P){int c2[6];if(mem){map<pair<int,int>,int>id;for(int i=0;i<K;i++){auto q=make_pair(cur[i],f.cl[i]);if(!id.count(q)){int z=id.size();id[q]=z;}c2[i]=id[q];}}else copy(f.cl,f.cl+K,c2);copy(c2,c2+K,cur);
  int a=f.a,k=f.k;for(db t=0;t<f.amt;t+=h){if(p[a][k]<=1e-12||x[a]>=1)break;x[a]+=h;d[a][k]+=h;db c=be*(1-x[a])*h;if(c<0)c=0;
   for(int r=0;r<2&&c>1e-15;r++){db w=0;for(int i=0;i<K;i++)if(r||cur[i]==cur[k])w+=s.m[i]/M*p[a][i];if(w<=c){for(int i=0;i<K;i++)if(r||cur[i]==cur[k])p[a][i]=0;c-=w;}else{for(int i=0;i<K;i++)if(r||cur[i]==cur[k])p[a][i]*=1-c/w;c=0;}}
   db S=0;for(int i=0;i<K;i++)S+=d[0][i]*p[1][i]+d[1][i]*p[0][i];best=max(best,S);}}return best;}
int main(){for(db be:{2.02,2.1,2.3,2.6}){db z=sqrt(1-2/be);printf("beta %.2f 1-zeta %.4f",be,1-z);for(int mem=1;mem>=0;mem--){Pl B;db bv=0;auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<db>(chrono::steady_clock::now()-t0).count();};
  while(el()<11){Pl c;c.K=2+G()%4;for(int i=0;i<6;i++)c.m[i]=pow(U(),2)+1e-4;int L=2+G()%6;for(int j=0;j<L;j++){Ph f;f.a=G()%2;f.k=G()%c.K;f.amt=U()*.6;for(int i=0;i<6;i++)f.cl[i]=G()%3;c.P.push_back(f);}db v=eval(c,be,mem,.004);
   for(int it=0;it<600;it++){Pl e=c;int r=G()%5;auto&f=e.P[G()%e.P.size()];if(r==0)f.amt=max(0.,f.amt+.2*(U()-.5));if(r==1)f.cl[G()%6]=G()%3;if(r==2)f.k=G()%e.K;if(r==3)e.m[G()%6]*=exp(2*(U()-.5));if(r==4)f.a^=1;db w=eval(e,be,mem,.004);if(w>=v)v=w,c=e;}
   if(v>bv)bv=v,B=c;}
  printf(" | %s: step .004 %.4f, .001 %.4f, .0001 %.4f",mem?"refined only":"control, no memory",bv,eval(B,be,mem,.001),eval(B,be,mem,.0001));}puts("");fflush(stdout);}}
