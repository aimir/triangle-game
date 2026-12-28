#include "asim.h"
int main(int c,char**v){ifstream f(v[1]);int K;f>>K;vector<db>m(K);for(auto&x:m)f>>x;vector<Play>P;string a,b;db q;while(f>>a>>b>>q)P.push_back({(int)stoul(a,0,16),(int)stoul(b,0,16),q});
 Sim s;s.init(K,2.0001,m.data());s.rule=4050;s.phi0=0;s.par=1;s.thr=1e-4;s.key_=2;db last=0;Sim best=s;int bp=0,i=0;db h=.0025;
 for(auto&p:P){i++;int nn=max(1,(int)(p.amt/.01));for(int t=0;t<nn;t++){if(!s.play(p.A,p.B,p.amt/nn,h))break;if(s.maxS>last+1e-4){last=s.maxS;best=s;bp=i;}}}
 int u=best.wi,w=best.wj;printf("max ratio %.4f after play %d, pair %d-%d, S %.4f = T_u(w) %.4f + T_w(u) %.4f, K_uw %.3f F_uw %.3f\n",last,bp,u,w,best.S(u,w),best.T(u,w),best.T(w,u),(1-best.R[u][w])/2.0001,best.F[u][w]);
 for(int k=0;k<K;k++){db U=0;for(int j=0;j<K;j++)U+=m[j]*best.FF(k,j)*best.R[k][j];printf("%d m %.4f lev %.3f U %.3f g %.3f | m*d_u %.3f F_kw %.3f R_kw %.2f | m*d_w %.3f F_ku %.3f R_ku %.2f\n",k,m[k],best.level(k),U,pow(1-best.level(k),2),m[k]*best.d[u][k],best.FF(k,w),best.R[k][w],m[k]*best.d[w][k],best.FF(k,u),best.R[k][u]);}}
