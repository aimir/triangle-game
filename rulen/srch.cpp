// Fresh search over all schedules: random starts + annealing, may change structure. Masses log-uniform, tiny types allowed (>= MINM).
// value = largest S (or ratio, KEY=2) at an open pair; smallest value over steps h, h/2 (and h/4 for candidates). S is capped: a run stops at S>1.5.
// args: beta rule K nplays seed seconds h out [start schedule file]
#include "rsim.h"
mt19937_64 E(1);db U(){return (E()>>11)*0x1p-53;}db Gs(){static normal_distribution<db>n;return n(E);}
const db MINM=getenv("MINM")?atof(getenv("MINM")):1e-4;const int KEY=getenv("KEY")?atoi(getenv("KEY")):0;
struct Sc{int K;vector<db>m;vector<Play>P;};db be;int rule_;int lim=0;const int NS=getenv("NS")?atoi(getenv("NS")):60;
db msk(const Sc&c,int A){db s=0;for(int i=0;i<c.K;i++)if(A>>i&1)s+=c.m[i];return s;}
db ev(const Sc&c,db h,int key){Sim s;s.init(c.K,be,c.m.data());s.rule=rule_;s.par=1;s.phi0=0;s.thr=MINM*.5;s.key_=key;s.rfl=.12;for(auto&p:c.P){db a=p.amt,A=msk(c,p.A),B=msk(c,p.B);if(max(A,B)<.03)a=min(a,3*B);s.play(p.A,p.B,a,h);if(s.maxS>1.5)break;}return min(1.5,s.maxS);}
db val(const Sc&c,db h,db cut){db e=ev(c,h,KEY);if(e>cut)e=min(e,ev(c,h/2,KEY));if(e>cut)e=min(e,ev(c,h/4,KEY));if(e>cut+1e-3)e=min(e,ev(c,h/8,KEY));return e;}
void norm(Sc&c){db t=0;for(auto&x:c.m)x=max(x,MINM),t+=x;for(auto&x:c.m)x/=t;}
int rset(int K){int fu=(1<<K)-1;return U()<.7?1<<(E()%K):1+E()%fu;}db ram(){return U()<.4?1.2:U()*U()*1.2;}
Sc rnd(int K,int n){Sc c;c.K=K;for(int i=0;i<K;i++)c.m.push_back(U()<.4?MINM*pow(.1/MINM,U()):U());norm(c);int k=2+E()%n;while(k--)c.P.push_back({rset(K),rset(K),ram()});return c;}
void mut(Sc&t,int Km){int k=1+E()%3;while(k--){int i=E()%t.P.size();db u=U();
   if(u<.25)t.m[E()%t.K]*=exp(Gs()*(U()<.5?.05:.7));else if(u<.55)t.P[i].amt=min(1.4,max(1e-4,t.P[i].amt*exp(Gs()*(U()<.5?.04:.6))));else if(u<.63)swap(t.P[i],t.P[E()%t.P.size()]);
   else if(u<.71&&t.P.size()>2)t.P.erase(t.P.begin()+i);else if(u<.82&&(int)t.P.size()<lim)t.P.insert(t.P.begin()+E()%(t.P.size()+1),Play{rset(t.K),rset(t.K),ram()});
   else if(u<.86&&(int)t.P.size()<lim){Play p=t.P[i];db w=U();p.amt*=w;t.P[i].amt*=1-w;t.P.insert(t.P.begin()+E()%(t.P.size()+1),p);}
   else if(u<.96){if(U()<.5)(U()<.5?t.P[i].A:t.P[i].B)=1<<(E()%t.K);else (U()<.5?t.P[i].A:t.P[i].B)^=1<<(E()%t.K);if(!t.P[i].A)t.P[i].A=1;if(!t.P[i].B)t.P[i].B=1;}
   else if(t.K<Km){int j=E()%t.K;db w=U()<.5?MINM*3/t.m[j]:.2+.6*U();w=min(.5,w);t.m.push_back(t.m[j]*w);t.m[j]*=1-w;for(auto&p:t.P){if(p.A>>j&1)p.A|=1<<t.K;if(p.B>>j&1)p.B|=1<<t.K;}t.K++;}}norm(t);}
int main(int c,char**v){be=atof(v[1]);rule_=atoi(v[2]);int K=atoi(v[3]),n=atoi(v[4]);lim=n+4;E.seed(atoi(v[5]));db sec=atof(v[6]),h=atof(v[7]);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<db>(chrono::steady_clock::now()-t0).count();};
 Sc st;bool has=c>9;if(has){ifstream f(v[9]);f>>st.K;st.m.resize(st.K);for(auto&x:st.m)f>>x;string a,b;db q;while(f>>a>>b>>q)st.P.push_back({(int)stoul(a,0,16),(int)stoul(b,0,16),q});norm(st);lim=max(lim,(int)st.P.size()+4);}
 Sc B;db bv=-1;long N=0,R=0;db slice=getenv("SLICE")?atof(getenv("SLICE")):sec/8;
 while(el()<sec){R++;Sc a;db cur=-1;if(has){a=st;cur=val(a,h,-1);}else for(int i=0;i<NS;i++){Sc t=rnd(2+E()%(K-1),n);db e=val(t,h,cur);N++;if(e>cur)cur=e,a=t;}
  if(cur>bv)bv=cur,B=a;db s0=el(),sl=has?sec:slice;while(el()-s0<sl&&el()<sec){db T=.01*(1-(el()-s0)/sl);Sc t=a;mut(t,K);db e=val(t,h,cur-3*T);N++;if(e>=cur||U()<exp((e-cur)/max(T,1e-6))){a=t;cur=e;if(e>bv+1e-5){bv=e;B=t;}}if(bv>1.3)break;}
  if(getenv("LOG"))printf(" restart %ld end %.4f best %.4f\n",R,cur,bv);if(bv>1.3)break;}
 printf("rule %d beta %.4f K %d n %d seed %s: %.0fs evals %ld restarts %ld best %.4f | S at h..h/16:",rule_,be,K,n,v[5],el(),N,R,bv);for(db g=h;g>=h/16.1;g/=2)printf(" %.4f",ev(B,g,0));printf(" ratio %.4f\n",ev(B,h/8,2));
 ofstream o(v[8]);o.precision(8);o<<B.K;for(db x:B.m)o<<' '<<x;o<<'\n';for(auto&p:B.P)o<<hex<<p.A<<' '<<p.B<<dec<<' '<<p.amt<<'\n';}
