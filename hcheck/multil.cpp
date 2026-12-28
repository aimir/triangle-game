#include "trunk_l.h"
// Maker: hill climbing over s and up to 4 macro plays; value = Breaker's best min-slack found (heuristic inner optimiser); smaller is better for Maker
int main(int c,char**v){db be=atof(v[1]);int n=atoi(v[2]),tr=atoi(v[3]);G.seed(atoi(v[4]));db secs=atof(v[5]);int mx=atoi(v[6]);Star S(n,16*n);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<db>(chrono::steady_clock::now()-t0).count();};
 auto rs=[&]{int k=G()%3;Seg g;g.a=k==2;g.b=k!=0;g.lv=.02+.4*U()*U();return g;};
 auto pr=[&](const Tr&T,db r){printf("%.4f | s %.4f",r,T.s);for(auto&g:T.g)printf(" %s %.4f",g.a+g.b==0?"ZZ":g.a+g.b==1?"ZF":"FF",g.lv);};
 while(el()<secs){Tr B;db bv=9;vector<db>q;for(int i=0;i<6;i++){Tr T;T.s=.03+.47*U();int k=2+G()%(mx-1);while(k--)T.g.push_back(rs());db r=optB(T,S,be,tr/2,q);if(r<bv)bv=r,B=T;}
  int st=0;while(st<18&&el()<secs){Tr T=B;db u=U();if(u<.3)T.s=min(.5,max(.02,T.s*exp(.3*Ga())));else if(u<.65){auto&g=T.g[G()%T.g.size()];g.lv=min(.9,max(.005,g.lv*exp(.5*Ga())));}else if(u<.78)T.g[G()%T.g.size()]=rs();else if(u<.9&&(int)T.g.size()<mx)T.g.insert(T.g.begin()+G()%(T.g.size()+1),rs());else if(T.g.size()>2)T.g.erase(T.g.begin()+G()%T.g.size());
   db r=optB(T,S,be,tr,q);if(r<bv-1e-6){bv=r;B=T;st=0;}else st++;}
  db r2=optB(B,S,be,6*tr,q);printf("t %.0f value %.4f, more tries ",el(),bv);pr(B,max(bv,r2));puts("");fflush(stdout);}}
