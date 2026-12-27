#include "pfluid.h"
// structured attacks in the pessimistic model. args: name beta rule lam h
// Types that Maker has not yet treated differently are one group for Breaker (hidden).
int main(int c,char**v){db cl_=getenv("CLEAN")?atof(getenv("CLEAN")):.95;string a=v[1];db beta=atof(v[2]);int rule=atoi(v[3]);db lam=atof(v[4]),h=atof(v[5]);St s;vector<db>m;vector<Pl>p;vector<string>nm;int fi=0,fj=1;
 db A=c>6?atof(v[6]):0,Bp=c>7?atof(v[7]):0,Cp=c>8?atof(v[8]):0;
 if(a=="star"){m={1e-3,0};p={{1,3,.99}};}
 if(a=="attack3"){ // 0 I,1 J,2-4 RI,5-7 RJ,8 B ; hosts are raised on everything not yet used (I,J hidden in B)
  db mI=.1694,mJ=.0482,pI=.6438,pJ=.7863,mk=.002,x=.62,mi=1e-3;m={mi,mi,mI,mk,mk,mJ,mk,mk,0};int rest=A>0?0x100:0x103;
  for(int z=0;z<2;z++){int b=2+3*z;db P=z?pJ:pI,t0=1-P;db l1=min(P,1-(t0+(x-t0)*.25)),l2=min(P,1-(t0+(x-t0)*.75));int R=z||A>0?rest:rest|0xe0;p.push_back({7<<b,R,l2});p.push_back({3<<b,R,l1-l2});p.push_back({1<<b,R,P-l1});}
  for(int z=0;z<2;z++){int b=2+3*z;db P=z?pJ:pI,t0=1-P;p.push_back({1<<z,1<<b,t0});p.push_back({1<<z,2<<b,(x-t0)/2});p.push_back({1<<z,4<<b,(x-t0)/2});}}
 if(a=="relabel"){ // 0 i1,1 i0,2 A1,3 A0,4 P,5 F
  db l1=A?A:.05,l2=Bp?Bp:.05;m={1e-4,1e-4,.004,.004,.2,0};
  p={{8,16,l1},{1,4,.55},{32,16,l1},{2,8,.55}};}
 if(a=="macro"){ // F internal to z1, i1 on A1 in F; F on to z2, i0 on A0 in F ; 0 i1 1 i0 2 A1 3 A0 4 F 5 L
  db z1=A?A:.05,z2=Bp?Bp:.05,f=Cp?Cp:.85;m={1e-3,1e-3,.02,.02,f-.04,0};p={{4|8|16,4|8|16,z1},{1,4,.6},{8|16,8|16,z2},{2,8,.6}};}
 if(a=="KL"){ // K raised on L, then fresh i stars K : 0 i 1 K 2 L
  db s0=A?A:1./3,k=Bp?Bp:.5;m={1e-3,k,0};p={{2,5,s0},{1,2,.7}};}
 if(a=="KLKL"){ // two host sets, I on K1, J on K2 : 0 I 1 J 2 K1 3 K2 4 L
  db s0=A?A:1./3,k=Bp?Bp:.25;m={.01,.01,k,k,0};p={{4,16|3|8,s0},{8,16|3,s0},{1,4,.8},{2,8,.8}};}
 if(a=="steer"){ // I on R up to x (R closed), then I internal / on hosts H with F=1, then two halves
  db x=A?A:.268,r=Bp?Bp:.464;m={.03,.03,r,0};p={{1,4,x},{2,4,x},{1,1,.2},{2,2,.2},{1,8,.6},{2,8,.6}};}
 db t=0;for(int i=0;i+1<(int)m.size();i++)t+=m[i];m.back()=1-t;s.init(m.size(),beta,m.data());s.rule=rule;s.lam=lam;s.clean=cl_;
 db worst=0,wS=0;s.hook=[&](const St&z){db T[KM][KM],V[KM][KM];z.Tm(T);z.Tm(V,1);db o[KM];int cc,se[KM];for(int i=0;i<z.K;i++){z.SD(i,T,o,cc,se);for(int x=0;x<cc;x++){db X=0,Y=0;for(int k=0;k<z.K;k++)if(se[x]>>k&1){X+=z.m[k]*z.W[i][k];Y+=z.m[k]*z.W[i][k]*(T[i][k]+T[k][i]);}if(X>=.02&&Y/X>=.15&&Y/X<=.8)worst=max(worst,o[x]);}
   for(int j=0;j<z.K;j++)if(z.W[i][j]>1e-4)wS=max(wS,V[i][j]+V[j][i]);}};
 for(auto&q:p){bool ok=s.play(q.A,q.B,q.amt,h);printf("  %x-%x %.3f %s worst SD %.4f max typical S of an open pair %.3f lev",q.A,q.B,q.amt,ok?"ok":"stuck",worst,wS);for(int i=0;i<s.K;i++)printf(" %.3f",s.level(i));puts("");}
 db T[KM][KM];s.Tm(T);printf("%s beta %.4f rule %d: worst SD %.4f (2/beta %.4f)  final pair S^F %.3f W %.3f  cleaned %.4f\n",a.c_str(),beta,rule,worst,2/beta,T[fi][fj]+T[fj][fi],s.W[fi][fj],s.cleaned);}
