// structured starts for the search: hosts are raised one bulk block after the other ("sequential stars"), then small stars on hosts, then hill climbing over all schedules.
// args: beta nH nB nI rule h seed seconds par phi0 hostmass tiny     types: hosts 0..nH-1, small stars nH..nH+nI-1, blocks after that
#include "asim.h"
mt19937_64 E;db U(){return (E()>>11)*0x1p-53;}db Gs(){static normal_distribution<db>n;return n(E);}
int K,nH,nB,nI,rule_;db beta_,par_,phi_,hm,tiny;struct Sch{vector<db>lm;vector<Play>p;};
void masses(const Sch&c,db*m){db s=0;for(int i=0;i<K;i++)s+=exp(c.lm[i]);for(int i=0;i<K;i++)m[i]=max(tiny,exp(c.lm[i])/s);s=0;for(int i=0;i<K;i++)s+=m[i];for(int i=0;i<K;i++)m[i]/=s;}
db ev(const Sch&c,db h,bool pr=false){db m[KM];masses(c,m);Sim s;s.init(K,beta_,m);s.rule=rule_;s.par=par_;s.phi0=phi_;s.thr=tiny*.4;for(auto&p:c.p){s.play(p.A,p.B,p.amt,h);if(pr){printf(" play %x-%x %.4f maxS %.4f (%d,%d) minQ %.4f(%d) lev",p.A,p.B,p.amt,s.maxS,s.wi,s.wj,s.minQ,s.wq);for(int i=0;i<K;i++)printf(" %.2f",s.level(i));puts("");}}
 if(pr){printf(" m");for(int i=0;i<K;i++)printf(" %.4f",m[i]);puts("");}return s.maxS;}
int sub(int lo,int n){return (1+E()%((1<<n)-1))<<lo;}
Play rp(){Play p;int a=E()%10;if(a<5){p.A=U()<.8?1<<(E()%nH):sub(0,nH);p.B=U()<.7?1<<(nH+nI+E()%nB):sub(nH+nI,nB);}else if(a<8){p.A=U()<.8?1<<(nH+E()%nI):sub(nH,nI);p.B=U()<.7?1<<(E()%nH):U()<.5?sub(0,nH):sub(nH+nI,nB);}else{p.A=1+E()%((1<<K)-1);p.B=1+E()%((1<<K)-1);}p.amt=U()<.5?1.2:U()*U();return p;}
Sch rnd(){Sch c;for(int i=0;i<K;i++)c.lm.push_back(i<nH?log(hm/nH)+Gs()*.7:i<nH+nI?log(tiny*(1+4*U())):log((1-hm)/nB)+Gs()*.4);
 for(int i=0;i<nH;i++){vector<int>o(nB);iota(o.begin(),o.end(),0);if(U()<.7)shuffle(o.begin(),o.end(),E);int n=1+E()%nB;db a=U()<.6?1.2:.1+.4*U();for(int j=0;j<n;j++)c.p.push_back({1<<i,1<<(nH+nI+o[j]),a});}
 int n=2+E()%6;for(int j=0;j<n;j++){Play p=rp();if(U()<.7){p.A=1<<(nH+E()%nI);p.B=1<<(E()%nH);}c.p.push_back(p);}
 for(int i=0;i<nI;i++){if(U()<.6)c.p.push_back({1<<(nH+i),(1<<nH)-1,U()<.5?1.2:U()});c.p.push_back({1<<(nH+i),((1<<nB)-1)<<(nH+nI),1.2});}
 if(nI>1)c.p.push_back({1<<nH,2<<nH,1.2});return c;}
Sch mut(Sch c){int n=1+E()%3;while(n--){db u=U();int i=E()%c.p.size();if(u<.25)c.lm[E()%K]+=Gs()*(U()<.5?.1:.8);else if(u<.55)c.p[i].amt=min(1.4,max(1e-4,c.p[i].amt*exp(Gs()*(U()<.5?.05:.6))));else if(u<.65){int j=E()%c.p.size();swap(c.p[i],c.p[j]);}else if(u<.85){Play q=rp();if(U()<.5)q.amt=c.p[i].amt;c.p[i]=q;}else if(u<.93&&c.p.size()<30)c.p.insert(c.p.begin()+i,rp());else if(c.p.size()>3)c.p.erase(c.p.begin()+i);}return c;}
int main(int c,char**v){beta_=atof(v[1]);nH=atoi(v[2]);nB=atoi(v[3]);nI=atoi(v[4]);K=nH+nB+nI;rule_=atoi(v[5]);db h=atof(v[6]);E.seed(atoi(v[7]));db sec=atof(v[8]);par_=atof(v[9]);phi_=atof(v[10]);hm=atof(v[11]);tiny=atof(v[12]);
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<db>(chrono::steady_clock::now()-t0).count();};Sch B;db bv=-1;long ne=0;int rs=0;
 while(el()<sec){Sch C;db cv=-1;for(int i=0;i<10;i++){Sch t=rnd();db e=ev(t,h);ne++;if(e>cv)cv=e,C=t;}cv=min(cv,min(ev(C,h/2),ev(C,h/4)));int fail=0;while(fail<400&&el()<sec){Sch t=mut(C);db e=ev(t,h);ne++;if(e>cv+1e-6){e=min(e,min(ev(t,h/2),ev(t,h/4)));ne+=2;}if(e>cv+1e-6)cv=e,C=t,fail=0;else fail++;if(cv>1.3)break;}rs++;if(cv>bv)bv=cv,B=C;if(bv>1.3)break;}
 printf("beta %.4f hosts %d blocks %d small %d rule %d par %.2f phi %.2f hostmass %.3f tiny %.4f seed %s: evals %ld restarts %d best S %.4f; h %.4f h/2 %.4f h/4 %.4f h/8 %.4f (star %.4f)\n",beta_,nH,nB,nI,rule_,par_,phi_,hm,tiny,v[7],ne,rs,bv,ev(B,h),ev(B,h/2),ev(B,h/4),ev(B,h/8),1-sqrt(max(0.,1-2/beta_)));if(!getenv("QUIET"))ev(B,h/4,true);}
