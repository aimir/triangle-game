// continuation from the K=2 static state at which Phi must grow: play inside type 1, then a star from type 1 (and variants). args: beta h lam
#include "pfluid.h"
int main(int c,char**v){db b=atof(v[1]),h=atof(v[2]),lam=atof(v[3]);
 for(db y:{0.,.001,.003,.01,.03,.1})for(int all:{0,1}){db m[2]={.9303,.0697};St s;s.init(2,b,m);s.lam=lam;s.kap=1e-4;s.chunks=10;s.allsets=all;s.g[0]=0;s.g[1]=1;s.d[0][0]=.292;s.d[0][1]=s.d[1][0]=.007;s.F[0][0]=1;s.W[0][0]=.4;s.F[1][1]=s.W[1][1]=.01;
  St::Ord O;db p0=s.Phi(O,false);db t0=0;if(y>0){t0=s.play(2,2,y,h);}db p1=s.Phi(O,false);db sd1=s.maxSD;s.play(2,1,1.2,h);
  db T[KM][KM];s.Tm(T);printf("inner %.3f allsets %d Phi %.5f -> %.5f (W11 %.4f, lev1 %.3f) then star: max S^F %.3f, W10 %.4f maxSD(after inner) %.4f\n",y,all,p0,p1,s.W[1][1],s.level(1),s.maxS,s.W[1][0],sd1);}}
