// replays the K=4 schedule on which rule 1 showed SD>1 at beta=2.005. args: beta lam chunks kap nplays allsets useA
#include "pfluid.h"
int main(int c,char**v){db b=atof(v[1]),lam=atof(v[2]);int ch=atoi(v[3]);db kap=atof(v[4]);int np=atoi(v[5]);bool all=c>6&&atoi(v[6]);
 vector<Pl>p={{8,0xc,.3533},{9,6,.0001},{4,1,.3168},{3,4,.0638},{0xc,3,.1386},{2,8,.0001},{1,1,.1531}};
 for(db h:{.005,.0025,.00125}){db m[4]={.45236,.34991,.13805,.05968};St s;s.init(4,b,m);s.lam=lam;s.chunks=ch;s.kap=kap;s.allsets=all;printf("h %.5f:",h);for(int i=0;i<np;i++){s.play(p[i].A,p[i].B,p[i].amt,h);printf(" %.4f(i%d K%x, S %.2f)",s.maxSD,s.sdi,s.sdK,s.maxS);}printf(" lev");for(int i=0;i<4;i++)printf(" %.3f",s.level(i));puts("");fflush(stdout);}}
