// the schedule (special mass .8) on which rule G fails, against several rules
#include "psim.h"
int main(){vector<db>m={.42466,.00112,.00322,.36559,.20541};vector<Play>P={{0xc,0x16,.1178},{2,0xa,1.4},{0xf,2,.1465},{2,0x13,.7247},{2,0x10,1.4}};
 for(int r:{0,1,2,3,4}){printf("rule %d:",r);for(db h:{.005,.0025,.00125,.000625}){Sim s;s.init(5,2.005,m.data());s.rule=r;s.lam=.17;s.mu=2-sqrt(2.);for(auto&p:P)s.play(p.A,p.B,p.amt,h);printf(" %.4f (pair %d-%d)",s.maxS,s.wi,s.wj);}puts("");}}
