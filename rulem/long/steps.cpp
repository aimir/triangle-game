#include "fast.h"
// ratio (S-xm)/(1-xm), xm=larger level of types 0,1, best over the plan, at fixed step h
int main(int c,char**v){Sim s;s.nm=1;db pi=atof(v[1]);ifstream f(v[2]);int K;f>>K;vector<db>m(K);for(auto&x:m)f>>x;struct P{int A,B;db a;};vector<P>p;string A,B;db a;while(f>>A>>B>>a)p.push_back({(int)stoul(A,0,16),(int)stoul(B,0,16),a});
 for(db h:{.04,.02,.01,.005,.0025,.00125,.000625}){s.init(K,2.02,m.data());s.rule=3;s.pi=pi;db br=0,bS=0;for(auto&q:p)for(int t=0;t<20;t++){if(!s.play(q.A,q.B,q.a/20,h,2))break;if(s.fb(0,1)>0){db S=s.S(0,1),x=max(s.x[0],s.x[1]);if(1-x>=.25){br=max(br,(S-x)/(1-x));bS=max(bS,S);}}}printf("h %.6f ratio %.4f S %.4f\n",h,br,bS);}}
