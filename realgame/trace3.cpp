// schedule found against rule 1 without cleaning. args: beta lam chunks h kap
#include "pfluid.h"
int main(int c,char**v){db b=atof(v[1]),lam=atof(v[2]),h=atof(v[4]);db m[4]={.32886,.16484,.34067,.16563};St s;s.init(4,b,m);s.lam=lam;s.chunks=atoi(v[3]);s.kap=atof(v[5]);s.clean=9;vector<array<db,3>>lg;s.lg=&lg;long k=0;int ev=atoi(v[6]);db fw=0;
 s.hook=[&](const St&z){if(z.level(3)>.1&&k++%ev==0){db T[KM][KM];z.Tm(T);St::Ord O;printf("lev1 %.3f lev3 %.3f Phi %g wasted %.5f |",z.level(1),z.level(3),z.Phi(O,false),z.wasted);for(int i=0;i<4;i++){db o[KM];int cn,se[KM];z.SD(i,T,o,cn,se);printf(" i%d",i);for(int x=0;x<cn;x++)printf(" %x:%.3f",se[x],o[x]);}map<pair<int,int>,db>M;db t=0;for(auto&e:lg)M[{(int)e[0],(int)e[1]}]+=e[2],t+=e[2];printf(" |");for(auto&q:M)printf(" (%d%d)%.2f",q.first.first,q.first.second,q.second/t);puts("");lg.clear();}};
 s.play(2,6,.0001,h);s.play(2,8,.2239,h);s.play(7,8,.0001,h);s.play(5,8,.2823,h);printf("max S %.3f maxSD %.3f\n",s.maxS,s.maxSD);}
