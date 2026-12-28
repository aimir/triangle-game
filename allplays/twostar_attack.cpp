// Hand-made attack on rule N ("need first"). Types: 0,1 tiny stars; 2,3 small partner sets B1,B2; 4 set E; 5 set C (never played); 6 the rest A.
// Plays: B1 x (A+E), B2 x (A+E) up to level y; E x A up to level yE (its surplus closes E to 0,1,C and gives 0,1 slack); 0 x B1 and 1 x B2 up to level x.
// args: beta rule y c e b tiny x yE   ; prints S of the pair (0,1), S over all open pairs before it, and the state, at steps .01 ... .000625
#include "asim.h"
int main(int n,char**v){db be=atof(v[1]);int rule=atoi(v[2]);db y=atof(v[3]),c=atof(v[4]),e=atof(v[5]),b=atof(v[6]),t=atof(v[7]),x=atof(v[8]),yE=atof(v[9]);
 vector<db>m={t,t,b,b,e,c,1-2*t-2*b-e-c};for(db h:{.01,.005,.0025,.00125,.000625}){Sim s;s.init(7,be,m.data());s.rule=rule;s.phi0=0;s.par=1;s.thr=1e-9;
  s.play(1<<2,1<<6|1<<4,y,h);s.play(1<<3,1<<6|1<<4,y,h);if(e>0)s.play(1<<4,1<<6,yE,h);db before=s.maxS;
  printf("h %.6f levels B %.3f E %.3f A %.3f | F(B,0) %.3f F(E,0) %.3f U0 %.4f",h,s.level(2),s.level(4),s.level(6),s.FF(2,0),s.FF(4,0),[&]{db u=0;for(int k=0;k<7;k++)u+=m[k]*s.FF(0,k)*s.R[0][k];return u;}());
  db s1=0,lv=0;for(int i=0;i<200;i++){if(!s.play(1,1<<2,x/200,h)||!s.play(2,1<<3,x/200,h))break;db q=s.FF(0,1)>0?s.S(0,1):-1;if(q>s1)s1=q,lv=s.level(0);if(q>1)break;}
  printf(" || max S(0,1) %.4f at level %.3f, F(0,B1) %.3f F(1,B1) %.3f rho(0,A) %.3f; other pairs: before %.3f\n",s1,lv,s.FF(0,2),s.FF(1,2),s.R[0][6],before);}}
