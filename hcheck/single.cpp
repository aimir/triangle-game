#include "trunk.h"
int main(int c,char**v){db be=atof(v[1]);int n=atoi(v[2]),tr=atoi(v[3]);Star S(n,16*n);vector<db>q;
 for(int kind=0;kind<3;kind++)for(db s:{.1,.2,.35,.5,.7})for(db l:{.02,.05,.1,.2,.35}){Tr T;T.s=s;int a=kind==2?1:0,b=kind==0?0:1;T.g={{a,b,l}};db r=optB(T,S,be,tr,q);printf("%s s %.2f level %.2f: best slack %+.4f\n",kind==0?"ZZ":kind==1?"ZF":"FF",s,l,r);fflush(stdout);}}
