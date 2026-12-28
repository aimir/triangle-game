// Random search for Maker plans against explicit rules in the limit game P0 (no credit, delay, tau). usage: labsrch beta B K seed seconds pi mode share e0 [show]; B>=99: one label per type. HH=step size. rtab.h: table of r for the one-label rule at beta 3.06.
// share: 0 one-label weights, 1 equal, 2 (e0+load), 3-5 needs first. Results: NOTES.md
#include "lab.h"
#include "rtab.h"
static db Gf(db a){a=min(1.,max(0.,a))*NR;int i=min(NR-1,(int)a);return RT[i]+(a-i)*(RT[i+1]-RT[i]);}
struct Pl{int A,B;db amt;};struct Gen{int K;vector<db>lm;vector<Pl>P;};
int BB;db be,PI_=.5;int MODE=0,SH=0;db E0=.1;
db eval(const Gen&g,db h,bool show=false){Sim s;s.G=Gf;s.pi=PI_;s.mode=MODE;s.sh=SH;s.e0=E0;db m[KM],t=0;for(int i=0;i<g.K;i++)t+=m[i]=exp(g.lm[i]);for(int i=0;i<g.K;i++)m[i]/=t;s.init(g.K,be,m,BB);db pen=0;
 for(auto&p:g.P){s.play(p.A,p.B,p.amt,h);if(show){if(&p==&g.P[0]){for(int i=0;i<g.K;i++)printf(" m%.1e",m[i]);puts("");}printf("  A%x B%x %.3f maxS %.3f x",p.A,p.B,p.amt,s.maxS);for(int i=0;i<g.K;i++)printf(" %.2f/%d",s.x[i],s.lab[i]);puts("");}if(s.maxS>1.05)break;}
 return s.maxS;}
int main(int c,char**v){be=atof(v[1]);BB=atoi(v[2]);int K=atoi(v[3]);int seed=atoi(v[4]);db secs=atof(v[5]);if(c>6)PI_=atof(v[6]);if(c>7)MODE=atoi(v[7]);if(c>8)SH=atoi(v[8]);if(c>9)E0=atof(v[9]);mt19937 r(seed);auto U=[&](){return (r()%1000003)/1000003.;};auto N=[&](){return sqrt(-2*log(U()+1e-9))*cos(6.2832*U());};
 auto rp=[&](){Pl p;p.A=1<<(r()%K);p.B=1<<(r()%K);if(U()<.3)p.A|=1<<(r()%K);if(U()<.5)p.B|=1<<(r()%K);if(U()<.15)p.B=p.A;p.amt=exp(log(.02)+U()*log(50.));return p;};
 auto t0=clock();auto T=[&](){return (clock()-t0)/(db)CLOCKS_PER_SEC;};db gb=0;Gen GB;const db h=getenv("HH")?atof(getenv("HH")):.03;int rs=0;
 while(T()<secs&&gb<1.02){rs++;Gen b;db bv=-1;for(int q=0;q<60;q++){Gen g;g.K=K;for(int i=0;i<K;i++)g.lm.push_back(U()<.4?-U()*3:-U()*14);int n=3+r()%6;for(int i=0;i<n;i++)g.P.push_back(rp());db e=eval(g,h);if(e>bv)e=min(e,eval(g,h/5));if(e>bv)bv=e,b=g;}
  int st=0;while(st<1500&&T()<secs&&bv<1.02){Gen g=b;int nm=1+r()%3;for(int q=0;q<nm;q++){db u=U();if(u<.25)g.lm[r()%K]+=N()*(U()<.5?.3:2);else if(u<.6)g.P[r()%g.P.size()].amt*=exp(N()*(U()<.5?.1:.6));else if(u<.75)g.P[r()%g.P.size()]=rp();else if(u<.87&&g.P.size()<14)g.P.insert(g.P.begin()+r()%(g.P.size()+1),rp());else if(u<.95&&g.P.size()>2)g.P.erase(g.P.begin()+r()%g.P.size());else{Pl&p=g.P[r()%g.P.size()];(U()<.5?p.A:p.B)^=1<<(r()%K);if(!p.A||!p.B)p=rp();}}
    for(auto&x:g.lm)x=min(1.,max(-16.,x));for(auto&p:g.P)p.amt=min(p.amt,3.);db e=eval(g,h);if(e>bv)e=min(e,eval(g,h/5));if(e>bv+1e-5)st=0;else st++;if(e>=bv)bv=e,b=g;}
  if(bv>gb){db f=eval(b,h/8);if(f>gb||gb==0){gb=f;GB=b;}}}
 printf("beta %.3f B %d K %d pi %.2f masses-shown mode %d share %d e0 %.2f seed %d: restarts %d time %.0f  best S fine(h/8) %.4f h/32 %.4f\n",be,BB,K,PI_,MODE,SH,E0,seed,rs,T(),gb,eval(GB,h/32));if(c>10)eval(GB,h/8,true);}
