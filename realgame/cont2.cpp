// from the K=2 state that passes both counts (small set H, almost closed inside, level .01): play on inside H, then a star from H. args: beta h lam
#include "pfluid.h"
int main(int c,char**v){db b=atof(v[1]),h=atof(v[2]),lam=atof(v[3]);
 for(db y:{0.,1e-4,3e-4,1e-3,3e-3,1e-2}){db m[2]={.0128,.9872};St s;s.init(2,b,m);s.lam=lam;s.kap=1e-4;s.chunks=10;s.allsets=true;s.g[0]=0;s.g[1]=1;s.d[0][0]=.166;s.d[0][1]=s.d[1][0]=.008;s.F[0][0]=s.W[0][0]=.01;
  St::Ord O;db p0=s.Phi(O,false);if(y>0)s.play(1,1,y,h);db p1=s.Phi(O,false),w=s.W[0][0],sd=s.maxSD;s.play(1,2,1.2,h);printf("inner %.4f Phi %.5f -> %.5f W_HH %.4f maxSD %.4f; then star: max S^F %.3f W_HB %.4f\n",y,p0,p1,w,sd,s.maxS,s.W[0][1]);}
 // from the start: raise H inside to level y (rule 1), then star
 for(db hh:{.01,.05,.1,.2,.3})for(db y:{.3}){db m[2]={hh,1-hh};St s;s.init(2,b,m);s.lam=lam;s.kap=1e-4;s.chunks=10;s.allsets=true;s.play(1,1,y,h);db l=s.level(0),sd=s.maxSD;s.play(1,2,1.2,h);printf("from start, H %.2f: inner level reached %.3f, maxSD %.4f; then star: max S^F %.3f W_HB %.4f\n",hh,l,sd,s.maxS,s.W[0][1]);}}
