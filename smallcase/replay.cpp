// Fixed schedules against the rules of psim.h, at steps .01 ... .00125 (and smaller). Prints the largest S of an open pair.
#include "psim.h"
int main(int c,char**v){db be=c>1?atof(v[1]):2.005;
 auto run=[&](const char*nm,vector<db>m,vector<Play>P,int rule,db clean=.95){printf("%-34s beta %.4f rule %2d:",nm,be,rule);for(db h:{.01,.005,.0025,.00125,.000625}){Sim s;s.init(m.size(),be,m.data());s.rule=rule;s.clean=clean;s.thr=5e-5;for(auto&p:P)s.play(p.A,p.B,p.amt,h);printf(" %.4f",s.maxS);}printf("  (star 1-zeta %.4f)\n",1-sqrt(1-2/be));};
 vector<db>m6={.04668,.01469,.00498,.93365},m1={.33894,.02217,.00499,.63390};vector<Play>p6={{0xc,6,.0477},{8,6,.1185},{8,4,.0978},{8,2,1.2}},p1={{2,9,.0422},{2,1,.1213},{7,6,.3444}};
 for(int r:{0,10,11,1,2})run("two stars (realgame no. 6)",m6,p6,r),run("realgame no. 1",m1,p1,r);
 // host plan (attack3): stars I, J on hosts R^I, R^J; types I,J,RI,RJ,B
 for(int r:{0,1,2})for(db f:{1.,.3}){db mk=2e-3;vector<db>m={mk,mk,.1694*f,.0482*f,0};m[4]=1-m[0]-m[1]-m[2]-m[3];vector<Play>p={{4,16,.6438},{8,16,.7863},{1,4,.3562*m[2]*1.},{2,8,.2137*m[3]},{1,8,1.3},{2,4,1.3},{1,16,1.3},{2,16,1.3},{1,2,1.3}};
  char nm[64];sprintf(nm,"hosts %.4f+%.4f, I,J",m[2],m[3]);run(nm,m,p,r);
  vector<Play>q={{4,16,.6438},{8,16,.7863},{1,4,1.3},{2,8,1.3},{1,8,1.3},{2,4,1.3},{1,16,1.3},{2,16,1.3},{1,2,1.3}};run(" same, full levels",m,q,r);}
 // H played inside first, then stars on H, B\H, both
 for(int r:{0,1})for(db h:{.05,.2,.5})for(db e:{.1,.3,.5}){vector<db>m={.002,.002,h,1-h-.004};vector<Play>p={{4,4,e},{1,4,1.3},{2,8,1.3},{1,8,1.3},{2,12,1.3},{1,2,1.3}};char nm[64];sprintf(nm,"H %.2f level %.1f, stars on H,B",h,e);run(nm,m,p,r);}
}
