// General search: two tiny types u=0, v=1 (NOT mirror images), other types with masses from MINM to 1 (several orders of tiny masses allowed), any plays.
// u and v may also be played together with other types (as clones) or be partners of anything.
// OBJ=0: largest S_uv;  OBJ=1: largest ratio (S-xm)/(1-xm), xm = larger level of u and v, only while 1-xm>=RF. Ratio 1 = Maker wins, 0 = plain star.  OBJ=2: largest S_uv while xm<=XC.
// OBJ=3: largest T_1(0)/(1-L_0) while L_0>=XC, 1-L_0>=RF. OBJ=4: largest T_1(0)/sqrt(2U_0/beta), same condition.
// OBJ=5: largest S_uv+phi(I_uv), phi(I)=sqrt(zeta^2+2I/beta), I by IV (fast.h), while 1-xm>=RF.
// OBJ=6: largest q_u/(1-x_u), q_u = largest F(u,k), while x_u>=XC, 1-x_u>=RF (S in the output is q_u, the next number the level used). OBJ=7: the same with L_u, OBJ=8 with Y_u.  CC LO: rule 9.
// NM TG WS: see fast.h.
// args: beta rule pi Kmax seed seconds slice out [start file]    env: OBJ RF XC H MINM LOG PMAX
#include "fast.h"
mt19937_64 E(1);db U(){return (E()>>11)*0x1p-53;}db Gs(){static normal_distribution<db>n;return n(E);}
db en(const char*n,db d){char*e=getenv(n);return e?atof(e):d;}
const db MINM=en("MINM",1e-7),RF=en("RF",.1),XC=en("XC",.5),H0=en("H",.04);const int OBJ=en("OBJ",0),PMAX=en("PMAX",16);
struct P1{int A,B;db a;};struct Sc{int K;vector<db>m;vector<P1>P;};db be,pi_;int rule_;
struct Res{db v=-1,S=0,x0=0,x1=0;int at=-1;};
Res ev(const Sc&c,db h){static Sim s;s.init(c.K,be,c.m.data());s.rule=rule_;s.pi=pi_;static const int nm_=en("NM",0),tg_=en("TG",0);static const db ws_=en("WS",.5);s.nm=nm_;s.tg=tg_;s.ws=ws_;static const int iv_=en("IV",0);s.iv=iv_;static const db cc_=en("CC",1.6);static const int lo_=en("LO",0);s.cc=cc_;s.lo=lo_;static const int le_=en("LE",0);s.le=le_;Res r;int id=0;
 auto look=[&]{if(OBJ==6||OBJ==7||OBJ==8){db q=s.q(0),x=s.x[0];if(OBJ==7){x=0;for(int k=0;k<s.K;k++)if(s.fb(0,k)>0)x=max(x,s.T(0,k));}if(OBJ==8)x=s.Y(0);if(x<XC||1-x<RF||q<=0)return;db v=q/(1-x);if(v>r.v)r={v,q,x,s.x[1],id};return;}if(s.fb(0,1)<=0)return;db S=s.S(0,1),xm=max(s.x[0],s.x[1]);db v=S;if(OBJ==1){if(1-xm<RF)return;v=(S-xm)/(1-xm);}else if(OBJ==2){if(xm>XC)return;}else if(OBJ==5){if(1-xm<RF)return;v=S+s.phi(s.I(0,1));}else if(OBJ>=3){db L=0;for(int k=0;k<s.K;k++)if(s.fb(0,k)>0)L=max(L,s.T(0,k));if(L<XC||1-L<RF)return;db b=s.T(1,0);v=OBJ==3?b/(1-L):b/sqrt(max(1e-9,2*s.U(0)/be));}if(v>r.v)r={v,S,s.x[0],s.x[1],id};};
 for(auto&p:c.P){bool q=(p.A|p.B)&3;if(!q){s.play(p.A,p.B,p.a,h,4);look();}else for(int t=0;t<4;t++){if(!s.play(p.A,p.B,p.a/4,h,2))break;look();}id++;if((OBJ<6&&r.v>1.4)||s.maxS>1)break;}
 return r;}
db val(const Sc&c,db h,db cut){db e=ev(c,h).v;if(e>cut)e=min(e,ev(c,h/2).v);if(e>cut)e=min(e,ev(c,h/4).v);return e;}
// BIP=1: all plays go between two fixed parts X (even types, u) and Y (odd types); v is in X if BV=0, in Y if BV=1.
const int BIP=en("BIP",0),BV=en("BV",0);const int XM=BIP?(0x5554|1|(BV?0:2)):-1,YM=BIP?(0xaaa8|(BV?2:0)):-1;
void norm(Sc&c){if(BIP)for(auto&p:c.P){int fu=(1<<c.K)-1;if(!(p.A&XM)||!(p.B&YM)){if((p.B&XM)&&(p.A&YM))swap(p.A,p.B);}p.A&=XM&fu;p.B&=YM&fu;if(!p.A)p.A=4;if(!p.B)p.B=8;}for(int i=0;i<2;i++)c.m[i]=min(max(c.m[i],1e-9),1e-6);db t=0;for(int i=2;i<c.K;i++)c.m[i]=max(c.m[i],MINM),t+=c.m[i];for(int i=2;i<c.K;i++)c.m[i]/=t;}
db ram(){return U()<.4?1.2:U()*U()*1.2;}int mac(int K){return U()<.75?4<<(E()%(K-2)):(int)((1+E()%((1<<(K-2))-1))<<2);}
db rm(){db u=U();return u<.5?U():u<.8?pow(10,-3*U()):MINM*pow(.1/MINM,U());}
Sc rnd(int Km){Sc c;if(U()<.7){int n=2+E()%max(1,(Km-2)/2-1);c.K=2+2*n;c.m={1e-8,1e-8};for(int i=0;i<n;i++){db x=rm();c.m.push_back(x);c.m.push_back(x);}
   auto st=[&]{int s=U()<.7?1<<(E()%n):1+E()%((1<<n)-1),r=0;for(int i=0;i<n;i++)if(s>>i&1)r|=12<<(2*i);return r;};int k=1+E()%5;while(k--)c.P.push_back({st(),st(),ram()});k=1+E()%2;while(k--){int s=st();db a=ram();c.P.push_back({1,s&0x5555,a});c.P.push_back({2,s&0xaaaa,a});}}
  else{c.K=max(4+BIP,(int)(4+E()%(Km-3)));c.m={1e-8,1e-8};for(int i=2;i<c.K;i++)c.m.push_back(rm());int k=1+E()%6;while(k--)c.P.push_back({mac(c.K),mac(c.K),ram()});k=2+E()%3;while(k--)c.P.push_back({U()<.5?1:2,mac(c.K),ram()});}norm(c);return c;}
void mut(Sc&t,int Km){int k=1+E()%3;while(k--){int i=E()%t.P.size();db u=U();
   if(u<.22)t.m[U()<.08?E()%2:2+E()%(t.K-2)]*=exp(Gs()*(U()<.5?.05:U()<.7?.5:2.5));
   else if(u<.50)t.P[i].a=min(1.4,max(1e-3,t.P[i].a*exp(Gs()*(U()<.5?.04:.5))));
   else if(u<.58)swap(t.P[i],t.P[E()%t.P.size()]);
   else if(u<.60){P1 p=t.P[i];t.P.erase(t.P.begin()+i);t.P.insert(t.P.begin()+E()%(t.P.size()+1),p);}
   else if(u<.67&&t.P.size()>2)t.P.erase(t.P.begin()+i);
   else if(u<.75&&(int)t.P.size()<PMAX)t.P.insert(t.P.begin()+E()%(t.P.size()+1),P1{mac(t.K),mac(t.K),ram()});
   else if(u<.79&&(int)t.P.size()<PMAX)t.P.insert(t.P.begin()+E()%(t.P.size()+1),P1{U()<.5?1:2,mac(t.K),ram()});
   else if(u<.82&&(int)t.P.size()<PMAX){P1 p=t.P[i];db w=U();p.a*=w;t.P[i].a*=1-w;t.P.insert(t.P.begin()+E()%(t.P.size()+1),p);}
   else if(u<.92){int&z=U()<.5?t.P[i].A:t.P[i].B;db w=U();if(w<.45)z=1<<(E()%t.K);else z^=1<<(E()%t.K);if(!z)z=4;if((t.P[i].A&3)&&(t.P[i].B&3))t.P[i].B&=~3;if(!t.P[i].B)t.P[i].B=4;}
   else if(u<.955&&t.K<Km){int j=2+E()%(t.K-2);if(BIP&&((j^t.K)&1))continue;db w=U()<.7?.5:pow(10,-3*U());t.m.push_back(t.m[j]*w);t.m[j]*=1-w;for(auto&p:t.P){if(p.A>>j&1)p.A|=1<<t.K;if(p.B>>j&1)p.B|=1<<t.K;}t.K++;}
   else if(u<.97&&t.K>4){int j=2+E()%(t.K-2),l=t.K-1;t.m[j]=t.m[l];t.m.pop_back();t.K--;auto f=[&](int A){int b=A>>l&1;A&=~(1<<l);A&=~(1<<j);if(b&&j!=l)A|=1<<j;return A;};vector<P1>Q;for(auto p:t.P){p.A=f(p.A);p.B=f(p.B);if(p.A&&p.B)Q.push_back(p);}if(Q.empty())Q.push_back({1,4,.5});t.P=Q;}
   else{int a=1+E()%2;auto sw=[&](int A){return (A&~3)|((A&1)<<1)|((A>>1)&1);};(void)a;for(auto&p:t.P)if(U()<.5&&((p.A|p.B)&3)){p.A=sw(p.A);p.B=sw(p.B);}}
   for(auto&p:t.P)if((p.A&3)&&(p.B&3))p.B=(p.B&~3)?p.B&~3:4;}norm(t);}
int main(int c,char**v){be=atof(v[1]);rule_=atoi(v[2]);pi_=atof(v[3]);int Km=atoi(v[4]);E.seed(atoi(v[5]));db sec=atof(v[6]),slice=atof(v[7]);bool has=c>9;Sc st;
 if(has){ifstream f(v[9]);f>>st.K;st.m.resize(st.K);for(auto&x:st.m)f>>x;string a,b;db q;while(f>>a>>b>>q)st.P.push_back({(int)stoul(a,0,16),(int)stoul(b,0,16),q});}
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<db>(chrono::steady_clock::now()-t0).count();};
 auto show=[&](const Sc&B){for(db h=H0;h>=H0/33;h/=2){Res r=ev(B,h);printf(" [%.4f S %.4f x %.3f %.3f]",r.v,r.S,r.x0,r.x1);}puts("");};
 if(sec<=0){show(st);return 0;}
 Sc B;db bv=-1;long N=0,R=0;db T0=en("T0",.02);
 while(el()<sec){R++;Sc a;db cur=-1;if(has)a=st,cur=val(a,H0,-1);else for(int i=0;i<300;i++){Sc t=rnd(Km);db e=val(t,H0,cur);N++;if(e>cur)cur=e,a=t;}
  if(cur>bv)bv=cur,B=a;db s0=el(),sl=slice;db lb=cur;while(el()-s0<sl&&el()<sec){db T=T0*pow(1-(el()-s0)/sl,2)+1e-6;Sc t=a;mut(t,Km);db e=val(t,H0,cur-3*T);N++;if(e>=cur||U()<exp((e-cur)/T)){a=t;cur=e;lb=max(lb,e);if(e>bv+1e-5){bv=e;B=t;}}if(bv>(OBJ>=6?9:1.3))break;}
  if(getenv("LOG")){printf(" restart %ld t %.0f end %.4f best %.4f\n",R,el(),lb,bv);fflush(stdout);}if(bv>(OBJ>=6?9:1.3))break;}
 printf("nm %d tg %d rule %d pi %.2f beta %.4f obj %d Kmax %d seed %s: %.0fs evals %ld restarts %ld best %.4f |",(int)en("NM",0),(int)en("TG",0),rule_,pi_,be,OBJ,Km,v[5],el(),N,R,bv);show(B);
 ofstream o(v[8]);o.precision(9);o<<B.K;for(db x:B.m)o<<' '<<x;o<<'\n';for(auto&p:B.P)o<<hex<<p.A<<' '<<p.B<<dec<<' '<<p.a<<'\n';}
