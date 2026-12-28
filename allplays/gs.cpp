// adversarial search over ALL Maker schedules (every play A x B of type sets is allowed), any masses.
// args: beta K P rule h seed seconds mmin [par] [phi0] [mode] ; mode 0 everything; 1: one side must be a proper subset; value: smallest of S at steps h,h/2,h/4
#include "asim.h"
mt19937_64 E;db U(){return (E()>>11)*0x1p-53;}db Gs(){static normal_distribution<db>n;return n(E);}
int K,Pn,rule_,mode=0;db beta_,mmin=1e-3,par_=1,phi_=.7;struct Sch{vector<db>lm;vector<Play>p;};
void masses(const Sch&c,db*m){db s=0;for(int i=0;i<K;i++)s+=exp(c.lm[i]);for(int i=0;i<K;i++)m[i]=max(mmin,exp(c.lm[i])/s);s=0;for(int i=0;i<K;i++)s+=m[i];for(int i=0;i<K;i++)m[i]/=s;}
db ev(const Sch&c,db h,bool pr=false){db m[KM];masses(c,m);Sim s;s.init(K,beta_,m);s.rule=rule_;s.par=par_;s.phi0=phi_;if(getenv("SIG"))s.sigx=atof(getenv("SIG"));s.thr=mmin*.4;static db tw=getenv("TWO")?atof(getenv("TWO")):0;s.two=tw;static int ky=getenv("KEY")?atoi(getenv("KEY")):0;s.key_=ky;for(auto&p:c.p){s.play(p.A,p.B,p.amt,h);if(pr){printf(" play %x-%x %.4f maxS %.4f (%d,%d) minQ %.4f(%d) lev",p.A,p.B,p.amt,tw>0?s.maxS2:s.maxS,tw>0?s.wi2:s.wi,tw>0?s.wj2:s.wj,s.minQ,s.wq);for(int i=0;i<K;i++)printf(" %.3f",s.level(i));puts("");}}
 if(pr){printf(" m");for(int i=0;i<K;i++)printf(" %.5f",m[i]);puts("");}return tw>0?s.maxS2:s.maxS;}
Play rp(){Play p;int full=(1<<K)-1;p.A=U()<.6?1<<(E()%K):1+E()%full;p.B=U()<.5?1<<(E()%K):1+E()%full;p.amt=U()<.3?1.2:U()*U();return p;}
Sch rnd(){Sch c;for(int i=0;i<K;i++)c.lm.push_back(-U()*(U()<.5?6:1.5));for(int i=0;i<Pn;i++)c.p.push_back(rp());return c;}
Sch mut(Sch c){int n=1+E()%3;while(n--){db u=U();int i=E()%c.p.size();if(u<.25)c.lm[E()%K]+=Gs()*(U()<.5?.1:1);else if(u<.6)c.p[i].amt=min(1.4,max(1e-4,c.p[i].amt*exp(Gs()*(U()<.5?.05:.6))));else if(u<.7){int j=E()%c.p.size();swap(c.p[i],c.p[j]);}else if(u<.93){Play q=rp();if(U()<.5)q.amt=c.p[i].amt;c.p[i]=q;}else c.p[i].amt=1e-4;}return c;}
int main(int c,char**v){beta_=atof(v[1]);K=atoi(v[2]);Pn=atoi(v[3]);rule_=atoi(v[4]);db h=atof(v[5]);E.seed(atoi(v[6]));db sec=atof(v[7]);mmin=atof(v[8]);if(c>9)par_=atof(v[9]);if(c>10)phi_=atof(v[10]);if(c>11)mode=atoi(v[11]);
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<db>(chrono::steady_clock::now()-t0).count();};Sch B;db bv=-1;long ne=0;int rs=0;
 while(el()<sec){Sch C;db cv=-1;for(int i=0;i<20;i++){Sch t=rnd();db e=ev(t,h);ne++;if(e>cv)cv=e,C=t;}cv=min(cv,min(ev(C,h/2),ev(C,h/4)));int fail=0;while(fail<400&&el()<sec){Sch t=mut(C);db e=ev(t,h);ne++;if(e>cv+1e-6){e=min(e,min(ev(t,h/2),ev(t,h/4)));ne+=2;}if(e>cv+1e-6)cv=e,C=t,fail=0;else fail++;if(cv>1.3)break;}rs++;if(cv>bv)bv=cv,B=C;if(bv>1.3)break;}
 printf("beta %.4f K %d P %d rule %d par %.2f phi %.2f mmin %.4f seed %s: evals %ld restarts %d best S %.4f; h %.4f h/2 %.4f h/4 %.4f h/8 %.4f (star %.4f)\n",beta_,K,Pn,rule_,par_,phi_,mmin,v[6],ne,rs,bv,ev(B,h),ev(B,h/2),ev(B,h/4),ev(B,h/8),1-sqrt(max(0.,1-2/beta_)));if(!getenv("QUIET"))ev(B,h/4,true);}
