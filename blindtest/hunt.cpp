// Search for Maker plans against a blind rule. Plans are stored with s = q*max(m(A),m(B)) (star level gained by the lighter side).
// usage: hunt beta eta seconds seed Kmax out.txt [start plan]   environment: RULE PW GAM THR MMIN OBJ(0 S,1 viol,2 S with both halves>=SM,3 viol with both halves>=SM, 4 viol at any pair, also closed) S0 SM HH NPL FAM
#include "bsim.h"
static double env(const char*n,double d){const char*s=getenv(n);return s?atof(s):d;}
struct G{int K;vector<db>m;struct Q{int A,B;db s;};vector<Q>p;};
db MMIN=env("MMIN",1e-3);int NPL=env("NPL",22);bool NUM=getenv("NUM"); // NUM: change only masses and amounts
db ms(const vector<db>&m,int A){db s=0;for(size_t i=0;i<m.size();i++)if(A>>i&1)s+=m[i];return s;}
void norm(G&g){for(int it=0;it<3;it++){db s=0;for(db&x:g.m)x=max(x,MMIN),s+=x;for(db&x:g.m)x/=s;}}
Plan toplan(const G&g){Plan P;P.K=g.K;P.m=g.m;for(auto&q:g.p)P.p.push_back({q.A,q.B,q.s/max(ms(g.m,q.A),ms(g.m,q.B))});return P;}
G fromplan(const Plan&P){G g;g.K=P.K;g.m=P.m;db s=0;for(db x:g.m)s+=x;for(db&x:g.m)x/=s;for(auto&q:P.p)g.p.push_back({q.A,q.B,min(9.,q.q*max(ms(g.m,q.A),ms(g.m,q.B)))});return g;}
int main(int c,char**v){Par p;p.be=atof(v[1]);p.eta=atof(v[2]);db sec=atof(v[3]);int seed=atoi(v[4]),KX=atoi(v[5]);string out=v[6];
 p.rule=env("RULE",100);p.pw=env("PW",30);p.gam=env("GAM",0);p.thr=env("THR",1e-3);p.tau=env("TAU",.3);p.th=env("TH",0);int OBJ=env("OBJ",1);db s0=env("S0",.5),sm=env("SM",.05),HH=env("HH",.05);int FAM=env("FAM",-1);
 gPA=env("PA",-1);gPB=env("PB",-1);mt19937_64 R(seed);auto U=[&]{return uniform_real_distribution<db>(0,1)(R);};auto N01=[&]{return normal_distribution<db>(0,1)(R);};auto I=[&](int n){return (int)(R()%n);};
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<db>(chrono::steady_clock::now()-t0).count();};
 auto val=[&](const Res&r){return OBJ==0?r.S-1:OBJ==1?r.viol:OBJ==2?(r.dual>-9?r.dual-1:-5+r.mh):OBJ==3?(r.dviol>-9?r.dviol:-5+r.mh):r.vall;};
 long ne=0;db floorv=-9;
 const bool EXT=env("EXT",0);auto ext=[&](const Plan&P,db thr){ // conservative extrapolation to eta=0: min(b,2b-a) with a at eta, b at eta/2; removes the part that is linear in eta (lag)
  Par q=p;db a=val(simulate(P,q,1e9,s0,sm,OBJ>=2));if(a<thr-20*p.eta)return a;q.eta=p.eta/2;db b=val(simulate(P,q,1e9,s0,sm,OBJ>=2));return min(b,2*b-a);};
 auto fit=[&](const G&g,db thr){Plan P=toplan(g);p.h=HH;ne++;if(EXT){db e=ext(P,thr);if(e<=thr)return e;p.h=HH/4;return min(e,ext(P,-9));} /* an improvement must also hold at a quarter of the step */ db a=val(simulate(P,p,1e9,s0,sm,OBJ>=2));if(a<thr)return a;p.h=HH/4;db b=val(simulate(P,p,1e9,s0,sm,OBJ>=2));return min(a,b);};
 auto rs=[&](int K){int A=0;while(!A){db q=U()<.7?1.3/K:.5;for(int i=0;i<K;i++)if(U()<q)A|=1<<i;}return A;};
 auto amt=[&]{return U()<.35?9.:(U()<.5?U():U()*U());};
 auto sz=[&](db lo,db hi){return exp(log(lo)+U()*(log(hi)-log(lo)));};
 function<G(int)> fam=[&](int f){G g;auto add=[&](db m){g.m.push_back(m);return 1<<(int)(g.m.size()-1);};auto pl=[&](int A,int B,db s){g.p.push_back({A,B,s});};db t=MMIN;
  if(f==0){ // late splitting: b into J1, stars K on J2, a through K
   int J1=add(U()),J2=add(U()),R0=add(U()<.5?U():t),K1=add(sz(t,.3)),K2=add(sz(t,.3)),a=add(sz(t,10*t)),b=add(sz(t,10*t));
   if(U()<.3)pl(rs(3),rs(3),amt());pl(b,J1,amt());pl(K1|(U()<.5?K2:0),J2,amt());if(U()<.5)pl(K2,U()<.5?J2|R0:J2,amt());pl(a,K1,amt());if(U()<.6)pl(a,K2,amt());if(U()<.5)pl(b,J1|(U()<.5?R0:0),amt());if(U()<.5)pl(a,U()<.5?J1|R0:J2|R0,amt());if(U()<.3)pl(b,K1|K2,amt());if(U()<.3)pl(a,J1|J2|R0,9);
   if(U()<.3){auto w=g.p;for(auto&x:w)x.s*=.5,(void)0;g.p.insert(g.p.end(),w.begin(),w.end());}}
  else if(f==1){ // small clusters
   int n=2+I(3);vector<int>L,C;for(int i=0;i<n;i++)L.push_back(add(sz(.02,1)));db r=U();if(r<.7)for(int i=0;i<n;i++)C.push_back(add(sz(t,.2)));int a=add(sz(t,5*t)),b=add(sz(t,5*t));
   db s=amt();for(int i=0;i<n;i++){if(C.empty())pl(L[i],L[i],s);else pl(C[i],L[i],s);}int all=0;for(int x:L)all|=x;auto&T=C.empty()?L:C;
   bool opp=U()<.5;db e=U()*.5;for(int i=0;i<n;i++){pl(a,T[i],e);pl(b,opp?T[n-1-i]:T[i],e);}if(U()<.5)pl(a,all,9);if(U()<.5)pl(b,all,9);}
  else if(f==2){ // tiny sets joined to each other, then to everything
   int n=2+I(3);vector<int>T;int all=0;for(int i=0;i<n;i++)T.push_back(add(sz(t,.1))),all|=T.back();int J=add(U()),J2=add(U());
   for(int i=0;i<n;i++)if(U()<.8)pl(T[i],T[(i+1)%n],amt());if(U()<.3)pl(all,all,amt());for(int i=0;i<n;i++)pl(T[i],U()<.4?J:(U()<.5?J2:J|J2),amt());pl(T[0],all|J|J2,9);}
  else if(f==3){ // stars completed in opposite orders, then joined
   int n=2+I(3);vector<int>J;int all=0;for(int i=0;i<n;i++)J.push_back(add(sz(.05,1))),all|=J.back();int K1=add(sz(t,.2)),K2=add(sz(t,.2)),a=add(sz(t,5*t)),b=add(sz(t,5*t));db s=U()*.6;
   for(int i=0;i<n;i++){pl(K1,J[i],s);pl(K2,J[n-1-i],s);}pl(a,K1,amt());pl(b,K2,amt());if(U()<.5)pl(a,K2,amt());if(U()<.5)pl(b,K1,amt());pl(a,all,U()<.5?9:U());if(U()<.5)pl(b,all,9);}
  else if(f==4){ // the plan that beats the "need first" rule
   int A1=add(sz(t,.1)),A2=add(sz(t,.1)),r=add(sz(.01,.4)),C=add(1),u=add(t),w=add(t);pl(r,C,.5+.5*U());pl(A1|A2,r,.5+.5*U());pl(C,C,amt());pl(u,A1,amt());pl(w,A2,amt());if(U()<.5)pl(u,C|r,9);if(U()<.5)pl(w,C|r,9);}
  else if(f==5){ // rounds
   int n=4+I(max(1,KX-5));for(int i=0;i<n;i++)add(U()<.5?U():sz(t,.3));int k=2+I(4);vector<G::Q>w;for(int i=0;i<k;i++)w.push_back({rs(n),rs(n),.05+.3*U()});int rep=2+I(4);for(int j=0;j<rep;j++)for(auto&x:w)g.p.push_back(x);pl(1<<I(n),(1<<n)-1,9);}
  else if(f==7){ // late splitting by hand: b plays J1 (which has slack) while J2 is kept needy, so Breaker closes b to J2 where b never played; stars K_i on parts of J2; a plays the K_i
   int r=1+I(3);int J1=add(sz(.1,.8));vector<int>J,Q;int all2=0,Ks=0;for(int i=0;i<r;i++)J.push_back(add(sz(.1,1))),all2|=J.back();for(int i=0;i<r;i++)Q.push_back(add(sz(t,.1))),Ks|=Q.back();int b=add(sz(t,.02)),a=add(sz(t,.01));int n=1+I(5);
   db xc=sz(.01,.2),y=.1+.5*U(),sj=sz(.001,.1);if(U()<.8)pl(J1|(U()<.7?Ks:0),J1|(U()<.7?Ks:0),xc);bool kf=U()<.3;if(kf)for(int i=0;i<r;i++)pl(Q[i],J[i],U()<.6?9:U());
   for(int i=0;i<n;i++){pl(b,J1,y/n);if(U()<.8)pl(all2,all2,sj/n);}if(!kf)for(int i=0;i<r;i++)pl(Q[i],J[i],U()<.6?9:U());
   for(int i=0;i<r;i++)pl(a,Q[i],U()<.4?9:.5*U());if(U()<.5)pl(a,J1,U());if(U()<.5)pl(a,all2,U());if(U()<.3)pl(b,all2,U());}
  else if(f==8){ // tries to reach from the empty board the position of greedy.tex, Theorem "bad": B closed to Q, i open to B and Q with (i,B) tight, J_k open to i and B with partners Q_k; then i plays J_k
   int r=1+I(3);int i0=add(sz(t,.003)),B=add(sz(.02,.5)),Lg=add(sz(t,.02)),P=add(sz(.01,.4)),Fg=add(sz(.1,1));vector<int>J,Q;int Js=0,Qs=0;for(int k=0;k<r;k++)J.push_back(add(sz(t,.1))),Js|=J.back();for(int k=0;k<r;k++)Q.push_back(add(sz(.02,.5))),Qs|=Q.back();
   struct T{int a,b;db s;};vector<T>q;db s0=.05+.7*U();int n=1+I(3);for(int k=0;k<n;k++)q.push_back({i0,U()<.8?Lg:Lg|Fg,s0/n});n=1+I(2);for(int k=0;k<n;k++)q.push_back({B,P,(.02+.9*U())/n});for(int k=0;k<r;k++)q.push_back({J[k],Q[k],U()<.5?9:U()});
   if(U()<.7)q.push_back({B,Qs,U()<.5?9:sz(.01,.5)});if(U()<.4)q.push_back({Qs,P,sz(.01,.9)});if(U()<.4)q.push_back({Qs,Qs,sz(.01,.5)});if(U()<.3)q.push_back({B,B,sz(.01,.5)});if(U()<.4)q.push_back({Fg,Fg|(U()<.5?Js:0),sz(.01,.5)});if(U()<.3)q.push_back({Lg,Fg,sz(.01,.5)});
   shuffle(q.begin(),q.end(),R);for(auto&x:q)pl(x.a,x.b,x.s);for(int k=0;k<r;k++)pl(i0,J[k],U()<.4?9:.5*U());if(U()<.4)pl(i0,B|Js,9);}
  else{int n=4+I(max(1,KX-3));for(int i=0;i<n;i++)add(U()<.5?U():sz(t,.5));int k=2+I(12);for(int i=0;i<k;i++)pl(rs(n),rs(n),amt());}
  g.K=g.m.size();while(g.K<4){g.m.push_back(U());g.K++;}norm(g);return g;};
 auto mut=[&](G g){int n=1+(U()<.5)+(U()<.3)+(U()<.2);while(n--){db r=U()*(NUM?.5:1);int M=g.p.size();
   if(r<.25){int i=I(g.K);g.m[i]*=exp(N01()*(U()<.3?1.5:.2));norm(g);}
   else if(r<.5){int i=I(M);if(U()<.1)g.p[i].s=9;else{if(g.p[i].s>1.5)g.p[i].s=1;g.p[i].s=min(9.,max(1e-3,g.p[i].s*exp(N01()*(U()<.3?1.:.15))));}}
   else if(r<.62){int i=I(M);int&X=U()<.5?g.p[i].A:g.p[i].B;if(U()<.75)X^=1<<I(g.K);else X=rs(g.K);if(!X)X=1<<I(g.K);}
   else if(r<.70&&M<NPL){G::Q q={rs(g.K),rs(g.K),amt()};if(U()<.5)q=g.p[I(M)],q.s*=U();g.p.insert(g.p.begin()+I(M+1),q);}
   else if(r<.75&&M>1)g.p.erase(g.p.begin()+I(M));
   else if(r<.80&&M>1){int i=I(M-1);swap(g.p[i],g.p[i+1]);}
   else if(r<.84&&M<NPL){int i=I(M);auto q=g.p[i];db z=U();if(q.s>1)q.s=1;auto q2=q;q.s*=z;q2.s*=1-z;g.p[i]=q;g.p.insert(g.p.begin()+min(M,i+1+I(4)),q2);} // split a play in time
   else if(r<.93&&g.K<KX){int i=I(g.K),b=g.K;db z=.2+.6*U();g.m.push_back(g.m[i]*z);g.m[i]*=1-z;g.K++;int from=I(M+1);bool seq=U()<.3;vector<G::Q>np;for(int t=0;t<M;t++){auto q=g.p[t];bool ia=q.A>>i&1,ib=q.B>>i&1;
      if(t<from||(!ia&&!ib)){if(ia)q.A|=1<<b;if(ib)q.B|=1<<b;np.push_back(q);} // twins until play "from"
      else if(seq&&ia!=ib){np.push_back(q);if(ia)q.A=(q.A&~(1<<i))|1<<b;else q.B=(q.B&~(1<<i))|1<<b;np.push_back(q);}
      else{db w=U();if(w<.33){if(ia)q.A|=1<<b;if(ib)q.B|=1<<b;}else if(w<.66){if(ia)q.A=(q.A&~(1<<i))|1<<b;if(ib)q.B=(q.B&~(1<<i))|1<<b;}np.push_back(q);}}
      if((int)np.size()<=NPL)g.p=np;else for(auto&q:g.p){if(q.A>>i&1)q.A|=1<<b;if(q.B>>i&1)q.B|=1<<b;}norm(g);}
   else if(g.K>4){int i=I(g.K);auto rm=[&](int A){int lo=A&((1<<i)-1),hi=A>>(i+1);return lo|(hi<<i);};vector<G::Q>np;for(auto q:g.p){q.A=rm(q.A);q.B=rm(q.B);if(q.A&&q.B)np.push_back(q);}if(np.empty())continue;g.p=np;g.m.erase(g.m.begin()+i);g.K--;norm(g);}}
  return g;};
 G B;db best=-9;auto save=[&]{ofstream o(out);writeplan(o,toplan(B));};bool start=c>7;G G0;if(start){ifstream f(v[7]);G0=fromplan(readplan(f));best=fit(G0,-9);B=G0;}
 if(getenv("GEN")){int n=atoi(getenv("GEN"));for(int i=0;i<n;i++){G g=fam(FAM>=0?FAM:I(7));for(int j=0;j<10;j++)g=mut(g);ofstream o(out+to_string(i)+".txt");writeplan(o,toplan(g));}return 0;}
 int rst=0;map<int,db>fb;long NF=env("FAILS",500);while(el()<sec){G P;db f;int fm=-1;if(start&&(rst%2==0||getenv("ONLY"))){P=B;f=best;}else{fm=FAM>=0?FAM:I(9);P=fam(fm);f=fit(P,-9);for(int i=0;i<25;i++){G Q=fam(fm);if(Q.K>KX)continue;db e=fit(Q,f);if(e>f)f=e,P=Q;}}
  int fail=0;while(fail<NF&&el()<sec){G Q=mut(P);db e=fit(Q,f);if(e>=f){if(e>f+3e-3*fabs(f)+1e-6)fail=0;else fail++;f=e;P=Q;}else fail++;}
  rst++;p.h=HH/16;db ff=min(f,EXT?ext(toplan(P),-9):val(simulate(toplan(P),p,1e9,s0,sm,OBJ>=2)));if(!fb.count(fm)||ff>fb[fm])fb[fm]=ff;if(ff>best){best=ff;B=P;save();}
  if(getenv("LOG")){printf("%.0fs rst %d fam %d f %.5f fine %.5f K %d plays %zu | best %.5f evals %ld\n",el(),rst,fm,f,ff,P.K,P.p.size(),best,ne);fflush(stdout);}}
 printf("beta %.3f eta %g rule %d pw %d gam %g thr %g mmin %g obj %d Kmax %d: restarts %d evals %ld best %.5f |",p.be,p.eta,p.rule,p.pw,p.gam,p.thr,MMIN,OBJ,KX,rst,ne,best);for(auto&x:fb)printf(" f%d %.4f",x.first,x.second);printf(" | runs stopped by overflow %ld\n",gBadN);save();
}
