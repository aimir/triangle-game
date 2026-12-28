// Climbing with structure changes: starts from a schedule file (format of refine.cpp) and may split a type into two, merge plays, insert, delete, swap and change plays.
// Objective: ratio 1-(1-S)/(1-larger level) (key 2), smallest value over the steps hb, hb/2, hb/4. args: file beta rule seed seconds hb Kmax outfile [T0]
#include "asim.h"
mt19937_64 E(1);db U(){return (E()>>11)*0x1p-53;}db Gs(){static normal_distribution<db>n;return n(E);}
struct Sc{int K;vector<db>m;vector<Play>P;};db be;int rule_;
db ev(const Sc&c,db h,int key){Sim s;s.init(c.K,be,c.m.data());s.rule=rule_;s.par=1;s.phi0=0;s.thr=1e-4;s.key_=key;for(auto&p:c.P)s.play(p.A,p.B,p.amt,h);return s.maxS;}
db val(const Sc&c,db hb,db cut){db e=ev(c,hb,2);if(e>cut)e=min(e,ev(c,hb/2,2));if(e>cut)e=min(e,ev(c,hb/4,2));return e;}
void norm(Sc&c){db t=0;for(auto&x:c.m)x=max(x,1.5e-4),t+=x;for(auto&x:c.m)x/=t;}
int main(int c,char**v){Sc a;ifstream f(v[1]);f>>a.K;a.m.resize(a.K);for(auto&x:a.m)f>>x;string s1,s2;db q;while(f>>s1>>s2>>q)a.P.push_back({(int)stoul(s1,0,16),(int)stoul(s2,0,16),q});norm(a);
 be=atof(v[2]);rule_=atoi(v[3]);E.seed(atoi(v[4]));db sec=atof(v[5]),hb=atof(v[6]);int Km=atoi(v[7]);db T0=c>9?atof(v[9]):.004;auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<db>(chrono::steady_clock::now()-t0).count();};
 db cur=val(a,hb,-1);Sc B=a;db bv=cur;long n=0;printf("start %.4f\n",cur);
 auto save=[&]{ofstream o(v[8]);o.precision(8);o<<B.K;for(db x:B.m)o<<' '<<x;o<<'\n';for(auto&p:B.P)o<<hex<<p.A<<' '<<p.B<<dec<<' '<<p.amt<<'\n';};
 while(el()<sec){db T=T0*(1-el()/sec);Sc t=a;int k=1+E()%3;while(k--){int i=E()%t.P.size(),fu=(1<<t.K)-1;db u=U();
   if(u<.3)t.m[E()%t.K]*=exp(Gs()*(U()<.5?.03:.3));else if(u<.68)t.P[i].amt=min(1.4,max(1e-4,t.P[i].amt*exp(Gs()*(U()<.5?.03:.4))));else if(u<.74)swap(t.P[i],t.P[E()%t.P.size()]);
   else if(u<.80&&t.P.size()>3)t.P.erase(t.P.begin()+i);else if(u<.88&&t.P.size()<18){Play p;p.A=U()<.7?1<<(E()%t.K):1+E()%fu;p.B=U()<.6?1<<(E()%t.K):1+E()%fu;p.amt=U()*U();t.P.insert(t.P.begin()+E()%(t.P.size()+1),p);}
   else if(u<.91&&t.P.size()<18){Play p=t.P[i];db w=U();p.amt*=w;t.P[i].amt*=1-w;t.P.insert(t.P.begin()+E()%(t.P.size()+1),p);}
   else if(u<.95){(U()<.5?t.P[i].A:t.P[i].B)^=1<<(E()%t.K);if(!t.P[i].A)t.P[i].A=1;if(!t.P[i].B)t.P[i].B=1;}
   else if(t.K<Km){int j=E()%t.K;db w=U()<.3?3e-4/t.m[j]:.2+.6*U();w=min(.5,w);t.m.push_back(t.m[j]*w);t.m[j]*=1-w;for(auto&p:t.P){if(p.A>>j&1)p.A|=1<<t.K;if(p.B>>j&1)p.B|=1<<t.K;}t.K++;}}
  norm(t);db e=val(t,hb,cur-3*T);n++;if(e>=cur||U()<exp((e-cur)/max(T,1e-6))){a=t;cur=e;if(e>bv+1e-5){bv=e;B=t;}}if(cur<bv-.03)a=B,cur=bv;}
 save();printf("evals %ld types %d plays %zu best ratio %.4f\n",n,B.K,B.P.size(),bv);for(db h=hb;h>=hb/16.1;h/=2)printf("h %.6f S %.4f ratio %.4f\n",h,ev(B,h,0),ev(B,h,2));}
