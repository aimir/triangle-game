// compares fast.h with ../rulen/rsim.h on a schedule file: masses, then "A B amt" (hex masks). args: beta file steps
#include "fast.h"
namespace old{
#define KM KM2
#define db db2
#include "../rulen/rsim.h"
#undef KM
#undef db
}
int main(int c,char**v){double be=atof(v[1]);int N=atoi(v[3]);ifstream f(v[2]);int K;f>>K;vector<double>m(K);double t=0;for(auto&x:m)f>>x,t+=x;for(auto&x:m)x/=t;string a,b;double q;vector<tuple<int,int,double>>P;while(f>>a>>b>>q)P.push_back({stoul(a,0,16),stoul(b,0,16),q});
 for(int r=2;r<=3;r++){Sim s;s.init(K,be,m.data());s.rule=r;old::Sim o;o.init(K,be,m.data());o.rule=r==2?4050:7040;o.par=1;o.phi0=0;o.thr=0;o.nfix=N;
  double pn=0,po=0;for(auto[A,B,am]:P){int z=((A|B)&3)?4:1;for(int t=0;t<z;t++){s.play(A,B,am/z,1,6,N/z);o.nfix=N/z;o.play(A,B,am/z,1);o.rho();if(s.fb(0,1)>0)pn=max(pn,s.S(0,1));if(o.FF(0,1)>0)po=max(po,o.S(0,1));}}o.rho();double e=0,ed=0;for(int i=0;i<K;i++)for(int j=0;j<K;j++)e=max(e,fabs(s.fb(i,j)-o.FF(i,j))),ed=max(ed,fabs(s.S(i,j)-o.S(i,j)));
  printf("rule %d steps %d: maxS new %.4f old %.4f | largest difference in F %.4f, in S %.4f | largest S01 while open: new %.4f old %.4f\n",r,N,s.maxS,o.maxS,e,ed,pn,po);}}
