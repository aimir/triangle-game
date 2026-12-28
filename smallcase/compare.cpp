// Same random schedules, type-uniform rule: simulator of realgame/pfluid.h (W updated by its own differential equation) against W = F*rho (psim.h).
#define St StP
#define Pl PlP
#include "../realgame/pfluid.h"
#undef St
#undef Pl
#define KM KM2
#include "psim.h"
#undef KM
int main(){mt19937 E(5);auto U=[&]{return E()/4294967296.;};
 for(db h:{.005,.0025,.00125}){E.seed(5);db ew=0,ef=0,es=0;int n=0;for(int t=0;t<60;t++){int K=3+E()%3;db m[12],s=0;for(int i=0;i<K;i++)s+=m[i]=exp(-3*U());for(int i=0;i<K;i++)m[i]/=s;StP a;a.init(K,2.05,m);a.rule=0;a.stopSD=false;Sim b;b.init(K,2.05,m);b.rule=1;
   bool bad=false;for(int p=0;p<5&&!bad;p++){int A=1<<(E()%K),B=1<<(E()%K);db amt=.3*U();db mA=0,mB=0;for(int i=0;i<K;i++){if(A>>i&1)mA+=m[i];if(B>>i&1)mB+=m[i];}amt=min(amt,.8*mB/max(mA,mB));a.play(A,B,amt,h);b.play(A,B,amt,h,false);bad=a.maxS>.97||b.maxS>.97;}if(bad)continue;n++;
   for(int i=0;i<K;i++)for(int j=0;j<K;j++){ew=max(ew,fabs(a.W[i][j]-b.F[i][j]*b.R[i][j]));if(a.W[i][j]>1e-3)ef=max(ef,fabs(a.F[i][j]-b.F[i][j]));}}
  printf("h %.5f: %d schedules, largest difference in W %.5f, in F (open pairs) %.5f\n",h,n,ew,ef);}}
