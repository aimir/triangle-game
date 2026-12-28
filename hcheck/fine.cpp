#include "trunk.h"
// optimise at n0,np0 then re-evaluate at finer grids; and re-optimise locally
int main(int c,char**v){db be=atof(v[1]);int n0=atoi(v[2]),np=atoi(v[3]),tr=atoi(v[4]);int kind=atoi(v[5]);db s=atof(v[6]),l=atof(v[7]);Star S(n0,np);Tr T;T.s=s;T.g={{kind==2?1:0,kind==0?0:1,l}};db r=-9;vector<db>q,bq;for(int rep=0;rep<3;rep++){db x=optB(T,S,be,tr,q);if(x>r)r=x,bq=q;}
printf("n %d np %d best %.5f |",n0,np,r);for(auto p:{pair<int,int>{20,80},{20,320},{40,160},{40,640},{80,320}}){Star R(p.first,p.second);printf(" (%d,%d) %.5f",p.first,p.second,evalB(T,bq,R,be));fflush(stdout);}puts("");Star R(n0,np);evalB(T,bq,R,be,1);}
