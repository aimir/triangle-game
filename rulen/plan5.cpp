// The five-play plan that beats rule N. types 0 u, 1 v, 2 A1, 3 A2, 4 R, 5 C, 6 Phi (never played).
// args: beta rule n(steps per play) y y1 y2 r phi a mu ; prints S(u,v) after every play. MAT=1 prints F, d, rho at the end.
#include "rsim.h"
int main(int c,char**v){db be=atof(v[1]);int rule=atoi(v[2]),n=atoi(v[3]);db y=atof(v[4]),y1=atof(v[5]),y2=atof(v[6]),r=atof(v[7]),ph=atof(v[8]),a=atof(v[9]),mu=atof(v[10]);
 db m[7]={mu,mu,a/2,a/2,r,1-r-ph-a-2*mu,ph};Sim s;s.init(7,be,m);s.rule=rule;s.par=1;s.phi0=0;s.thr=0;s.nfix=n;db z=sqrt(1-2/be);
 struct{const char*t;int A,B;db amt;}P[5]={{"R x C",16,32,y},{"A x R",12,16,y1},{"C x C",32,32,.9},{"u x A1",1,4,y2},{"v x A2",2,8,y2}};
 printf("beta %.4f (1-zeta %.4f) rule %d steps %d\n",be,1-z,rule,n);
 for(auto&p:P){s.maxS=0;s.play(p.A,p.B,p.amt,1);s.rho();printf("  %-6s levels u %.3f v %.3f A %.3f R %.3f C %.3f | F_RA %.4f F_RC %.4f F_CC %.4f F_CPhi %.4f F_uA1 %.4f F_vA1 %.4f F_uA2 %.4f | rho_CC %.3f | largest S of the play %.4f | S_uv %.4f, F_uv rho_uv %.3f\n",p.t,s.level(0),s.level(1),s.level(2),s.level(4),s.level(5),s.FF(4,2),s.FF(4,5),s.FF(5,5),s.FF(5,6),s.FF(0,2),s.FF(1,2),s.FF(0,3),s.R[5][5],s.maxS,s.S(0,1),s.FF(0,1)*s.R[0][1]);}}
