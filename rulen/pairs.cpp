// Search for two tiny vertices u, v with DISJOINT neighbourhoods. n macro types, each cut into two equal halves; Maker plays on whole macro types;
// a line "u B amt" raises u on the first halves and v on the second halves of the types in B, in 4 alternating pieces. Both u and v are simulated.
// value = largest S(u,v) while (u,v) is open. Every play has a fixed number of steps (N0, 2 N0; candidates are re-evaluated at 4 N0 as well; the result is printed for N0 .. 32 N0).
// args: beta rule nmax seed seconds N0 startfile|- outfile [T0]     startfile: n, masses, then lines "A B amt" (hex masks) or "u B amt"
#include "rsim.h"
mt19937_64 E(1);db U(){return (E()>>11)*0x1p-53;}db Gs(){static normal_distribution<db>n;return n(E);}
struct P1{int A,B;db amt;};struct Sc{int n;vector<db>m;vector<P1>P;};db be;int rule_;const db MU=getenv("MU")?atof(getenv("MU")):1e-8,MINM=getenv("MINM")?atof(getenv("MINM")):1e-3;bool pr=false;
int dbl(int A){int r=0;for(int i=0;i<16;i++)if(A>>i&1)r|=3<<(2*i+2);return r;}int hal(int A,int w){int r=0;for(int i=0;i<16;i++)if(A>>i&1)r|=1<<(2*i+2+w);return r;}
db ev(const Sc&c,int N){Sim s;int K=2*c.n+2;vector<db>m(K);m[0]=m[1]=MU;db t=0;for(db x:c.m)t+=x;for(int i=0;i<c.n;i++)m[2*i+2]=m[2*i+3]=c.m[i]/t*(1-2*MU)/2;s.init(K,be,m.data());s.rule=rule_;s.par=1;s.phi0=0;s.thr=0;s.nfix=N;db best=0;int id=0;
 auto look=[&](bool q){s.rho();db S=s.FF(0,1)>0?s.S(0,1):0;if(S>best)best=S;if(pr&&q){printf("  play %2d %x-%x %.4f: S_uv %.4f lev u %.3f |",id,c.P[id-1].A,c.P[id-1].B,c.P[id-1].amt,S,s.level(0));for(int i=0;i<c.n;i++)printf(" [%.3f F%.2f/%.2f]",s.level(2*i+2),s.FF(0,2*i+2),s.FF(0,2*i+3));printf(" max S so far %.3f\n",s.maxS);}};
 for(auto&p:c.P){id++;if(p.A==0){s.nfix=max(1,N/4);for(int q=0;q<4;q++){bool a=s.play(1,hal(p.B,0),p.amt/4,1),b=s.play(2,hal(p.B,1),p.amt/4,1);look(q==3||!(a||b));if(!(a||b))break;}s.nfix=N;}
  else{db mb=0;for(int i=0;i<c.n;i++)if(p.B>>i&1)mb+=c.m[i];s.play(dbl(p.A),dbl(p.B),p.amt,1);look(true);}}return best;}
db val(const Sc&c,int N,db cut){db e=ev(c,N);if(e>cut)e=min(e,ev(c,2*N));if(e>cut+1e-3)e=min(e,ev(c,4*N));return e;}
db ram(){return U()<.4?1.2:U()*U()*1.2;}int rset(int n){return U()<.6?1<<(E()%n):1+E()%((1<<n)-1);}
int main(int c,char**v){be=atof(v[1]);rule_=atoi(v[2]);int n=atoi(v[3]);E.seed(atoi(v[4]));db sec=atof(v[5]);int N0=atoi(v[6]);db T0=c>9?atof(v[9]):.01;bool rs=string(v[7])=="-";Sc st;
 if(!rs){ifstream f(v[7]);f>>st.n;st.m.resize(st.n);for(auto&x:st.m)f>>x;string s1,s2;db q;while(f>>s1>>s2>>q)st.P.push_back({s1=="u"?0:(int)stoul(s1,0,16),(int)stoul(s2,0,16),q});}
 if(sec<=0){for(int N=N0;N<=32*N0;N*=2)printf("N %d S_uv %.4f\n",N,ev(st,N));pr=true;ev(st,4*N0);return 0;}
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<db>(chrono::steady_clock::now()-t0).count();};
 auto rnd=[&]{Sc t;t.n=2+E()%(n-1);for(int i=0;i<t.n;i++)t.m.push_back(U()<.4?MINM*pow(.2/MINM,U()):U());int k=1+E()%5;while(k--)t.P.push_back({rset(t.n),rset(t.n),ram()});k=1+E()%2;while(k--)t.P.push_back({0,rset(t.n),ram()});return t;};
 Sc B;db bv=-1;long Nn=0,R=0;db slice=rs?(getenv("SLICE")?atof(getenv("SLICE")):sec/6):sec;
 while(el()<sec){R++;Sc a;db cur=-1;if(!rs)a=st,cur=val(a,N0,-1);else for(int i=0;i<200;i++){Sc t=rnd();db e=val(t,N0,cur);if(e>cur)cur=e,a=t;}if(cur>bv)bv=cur,B=a;db s0=el(),st0=cur;db lb=cur;Sc L=a;
  while(el()-s0<slice&&el()<sec&&bv<1.3){db T=T0*(1-(el()-s0)/slice);Sc t=a;int k=1+E()%3;while(k--){int i=E()%t.P.size();db u=U();
    if(u<.28)t.m[E()%t.n]*=exp(Gs()*(U()<.5?.05:.6));else if(u<.58)t.P[i].amt=min(1.4,max(1e-3,t.P[i].amt*exp(Gs()*(U()<.5?.04:.5))));else if(u<.66)swap(t.P[i],t.P[E()%t.P.size()]);
    else if(u<.74&&t.P.size()>2)t.P.erase(t.P.begin()+i);else if(u<.84&&t.P.size()<14){P1 p{U()<.25?0:rset(t.n),rset(t.n),ram()};t.P.insert(t.P.begin()+E()%(t.P.size()+1),p);}
    else if(u<.88&&t.P.size()<14){P1 p=t.P[i];db w=U();p.amt*=w;t.P[i].amt*=1-w;t.P.insert(t.P.begin()+E()%(t.P.size()+1),p);}
    else if(u<.95){int&z=(t.P[i].A&&U()<.5)?t.P[i].A:t.P[i].B;if(U()<.5)z=1<<(E()%t.n);else z^=1<<(E()%t.n);if(!z)z=1;}
    else if(t.n<n){int j=E()%t.n;db w=.03+.47*U();t.m.push_back(t.m[j]*w);t.m[j]*=1-w;for(auto&p:t.P){if(p.A>>j&1)p.A|=1<<t.n;if(p.B>>j&1)p.B|=1<<t.n;}t.n++;}}
   db tm=0;for(db x:t.m)tm+=x;for(db&x:t.m)x=max(x/tm,MINM);db e=val(t,N0,cur-3*T);Nn++;if(e>=cur||U()<exp((e-cur)/max(T,1e-6))){a=t;cur=e;if(e>lb)lb=e,L=t;if(e>bv+1e-5){bv=e;B=t;}}}
  if(getenv("LOG"))printf(" restart %ld start %.4f end %.4f best %.4f\n",R,st0,lb,bv);if(bv>=1.3)break;}
 printf("rule %d beta %.4f nmax %d seed %s start %s: %.0fs evals %ld restarts %ld best %.4f | N0..32N0:",rule_,be,n,v[4],v[7],el(),Nn,R,bv);for(int N=N0;N<=32*N0;N*=2)printf(" %.4f",ev(B,N));puts("");
 ofstream o(v[8]);o.precision(8);o<<B.n;for(db x:B.m)o<<' '<<x;o<<'\n';for(auto&p:B.P){if(p.A)o<<hex<<p.A;else o<<'u';o<<' '<<hex<<p.B<<dec<<' '<<p.amt<<'\n';}}
