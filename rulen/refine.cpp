// Takes one schedule (file: first line K, masses; then one play per line: hexmaskA hexmaskB amount) and
// (1) prints S and the ratio 1-(1-S)/(1-largest level) at finer and finer steps, (2) with a 6th argument climbs from it with that step as the coarsest.
// args: file beta rule hmin [seed seconds hbase]
#include "rsim.h"
mt19937_64 E(1);db U(){return (E()>>11)*0x1p-53;}db Gs(){static normal_distribution<db>n;return n(E);}
int K;vector<db>m0;vector<Play>P0;db be;int rule_;
db ev(const vector<db>&m,const vector<Play>&P,db h,int key,bool pr=false){Sim s;s.init(K,be,m.data());s.rule=rule_;s.par=1;s.phi0=0;s.thr=getenv("THR")?atof(getenv("THR")):1e-7;s.key_=key;for(auto&p:P){s.play(p.A,p.B,p.amt,h);if(pr){printf("  play %x-%x %.4f max %.4f (%d,%d) lev",p.A,p.B,p.amt,s.maxS,s.wi,s.wj);for(int i=0;i<K;i++)printf(" %.3f",s.level(i));puts("");}}return s.maxS;}
int main(int c,char**v){ifstream f(v[1]);f>>K;m0.resize(K);db t=0;for(auto&x:m0)f>>x,t+=x;for(auto&x:m0)x/=t;string a,b;db q;while(f>>a>>b>>q)P0.push_back({(int)stoul(a,0,16),(int)stoul(b,0,16),q});be=atof(v[2]);rule_=atoi(v[3]);db hm=atof(v[4]);
 for(db h=.01;h>=hm*.99;h/=2)printf("h %.6f  S %.4f  ratio %.4f\n",h,ev(m0,P0,h,0),ev(m0,P0,h,2));
 if(c>7){E.seed(atoi(v[5]));db sec=atof(v[6]),hb=atof(v[7]);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<db>(chrono::steady_clock::now()-t0).count();};auto val=[&](const vector<db>&m,const vector<Play>&P,db cut){db e=ev(m,P,hb,2);if(e>cut)e=min(e,ev(m,P,hb/2,2));return e;};db cv=val(m0,P0,-1);long n=0;
  while(el()<sec){auto m=m0;auto P=P0;int k=1+E()%3;while(k--){int i=E()%P.size();db u=U();if(u<.3)m[E()%K]*=exp(Gs()*.15);else if(u<.85)P[i].amt=min(1.4,max(1e-4,P[i].amt*exp(Gs()*.2)));else if(u<.9)swap(P[i],P[E()%P.size()]);else if(u<.94&&P.size()>3)P.erase(P.begin()+i);else{int fu=(1<<K)-1;Play p{U()<.6?1<<(int)(E()%K):1+(int)(E()%fu),U()<.5?1<<(int)(E()%K):1+(int)(E()%fu),U()<.3?1.2:U()*U()*.6};if(u<.97&&P.size()<30)P.insert(P.begin()+i,p);else P[i]=p;}}db s=0;for(db x:m)s+=x;for(db&x:m)x/=s;db e=val(m,P,cv);n++;if(e>cv+1e-6)cv=e,m0=m,P0=P;}
  printf("climbed with coarsest step %.5f: evals %ld ratio %.4f\n",hb,n,cv);for(db h=hb;h>=hb/8.1;h/=2)printf("h %.6f  S %.4f  ratio %.4f\n",h,ev(m0,P0,h,0),ev(m0,P0,h,2));ev(m0,P0,hb/2,2,true);printf("  m");for(db x:m0)printf(" %.5f",x);puts("");}}
