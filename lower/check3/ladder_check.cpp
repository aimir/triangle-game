// The ladder of Section 1 of counting.tex, played literally turn by turn with practical constants, against 14 Breakers.
// Own program (the ladder.cpp of the authors was not used). alpha = 1/A, m = floor(alpha q), T_i = floor(alpha N_{i-1}/ct), N_i = ceil(T_i/2),
// Delta_i = ceil(2T_i/m), stop rule D_i >= (K+1)mq. ct = 16 in the text; here ct = 4 is allowed, the counting condition for the open pair
// is then checked directly. N_0 is chosen such that T_K >= 4(K+1)q ("at most T/2 vertices have e > alpha q").
// real=1: Breaker answers all threats (K=1 only: for K>1 the degrees Delta_i exceed q at reachable sizes, see REPORT).
// usage: ladder_check q A K ct breaker makermode real seed
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef unsigned long long ull;
int main(int ac,char**av){ ll q=atoll(av[1]),A=atoll(av[2]);int K=atoi(av[3]);ll ct=atoll(av[4]);int br=atoi(av[5]),mk=atoi(av[6]),real=atoi(av[7]);mt19937_64 R(atoi(av[8]));
  double al=1.0/A;ll m=q/A; map<string,pair<ll,ll>> F; auto ck=[&](const char*s,bool ok){auto&p=F[s];p.first++;p.second+=!ok;};
  vector<ll> N(K+1),T(K+1),De(K+1); { ll need=4*(K+1)*q; for(int i=K;i>=1;i--){ N[i-1]=need*ct*A+ct*A; need=2*N[i-1]; } for(int i=1;i<=K;i++){T[i]=N[i-1]/(A*ct);N[i]=(T[i]+1)/2;De[i]=(2*T[i]+m-1)/m;} }
  ll n0=N[0]; int wd=(m+63)/64; vector<int> d(n0,0),c(n0,0),e(n0,0),Y(n0); iota(Y.begin(),Y.end(),0); vector<ull> cl(n0*wd,0); vector<char> pl(n0,0); vector<int> wi(n0,-1);
  unordered_set<ull> yy; auto key=[](ll a,ll b){if(a>b)swap(a,b);return((ull)a<<32)|(ull)b;}; vector<vector<int>> Wall; vector<ll> Dall; ll totalClaims=0; bool stopped=false; int si=0; vector<int> W; vector<vector<int>> nb; vector<int> partnerOf(n0*K,-1);
  double maxz=0; ll maxTurnsOpenChecks=0; double minOpenShare=1e9; double worstY=1e9,avgW=0; ll forced=0;
  for(int i=1;i<=K&&!stopped;i++){ // ---- step i
    si=i; ck("(3) before the step",true); for(int v:Y){ if(d[v]!=i-1||d[v]-(double)c[v]/q<(i-1)*(1-2*al)-1e-9) ck("(3) before the step",false); }
    shuffle(Y.begin(),Y.end(),R); if(mk==1) sort(Y.begin(),Y.end(),[&](int a,int b){return c[a]>c[b];});  // mk=1: W_i = the vertices with the smallest leads
    W.assign(Y.begin(),Y.begin()+m); vector<int> V(Y.begin()+m,Y.end()); nb.assign(m,{}); vector<int> plays(m,0); fill(wi.begin(),wi.end(),-1); for(int a=0;a<m;a++)wi[W[a]]=a;
    vector<char> inV(n0,0); for(int v:V)inV[v]=1; for(int v:V){for(int k=0;k<wd;k++)cl[(ll)v*wd+k]=0;e[v]=0;pl[v]=0;}
    ll oldpairs=0; for(ull k:yy){int a=k>>32,b=(int)(k&0xffffffff); if(wi[a]>=0&&inV[b]){cl[(ll)b*wd+(wi[a]>>6)]|=1ull<<(wi[a]&63);oldpairs++;} else if(wi[b]>=0&&inV[a]){cl[(ll)a*wd+(wi[b]>>6)]|=1ull<<(wi[b]&63);oldpairs++;}}
    ll sumD=0;for(ll x:Dall)sumD+=x; ck("closed pairs inside Y_{i-1} from old steps are extra claims",oldpairs<=sumD);
    vector<vector<char>> ww(m,vector<char>(m,0)); ll D=0,tq=0; double z0=0;for(int w:W)z0+=d[w]-(double)c[w]/q; ll cW0=0;for(int w:W)cW0+=c[w]; ll t=0,left=0,wwc=0;
    size_t ptr=0; ll dq=0; // helper pointers of the Breakers
    auto isop=[&](int a,int v){return !(cl[(ll)v*wd+(a>>6)]>>(a&63)&1);};
    auto WV=[&](int a,int v){ if(left<=0||!isop(a,v))return false; cl[(ll)v*wd+(a>>6)]|=1ull<<(a&63); c[W[a]]++;c[v]++;left--;return true;};  // not extra
    auto Wout=[&](int a,ll x){x=min(x,left);if(x<=0)return;c[W[a]]+=x;left-=x;};
    auto Vout=[&](int v,ll x){x=min(x,left);if(x<=0)return;c[v]+=x;e[v]+=x;left-=x;D+=x;};                                                   // extra
    auto YYc=[&](int a,int b){ if(left<=0||a==b||yy.count(key(a,b)))return false; yy.insert(key(a,b));c[a]++;c[b]++;e[a]++;e[b]++;left--;D++;return true;};
    auto WWc=[&](int a,int b){ if(left<=0||a==b||ww[a][b])return false; ww[a][b]=ww[b][a]=1;c[W[a]]++;c[W[b]]++;left--;wwc++;return true;};
    vector<int> playedv; size_t vp=0; 
    for(;t<T[i];){ // ---- one turn
      int a=-1,v=-1; // Maker: mk 0 random allowed open pair, 1 worst v (most claims) among samples, 2 fills one w after the other
      for(int tr=0;tr<4000;tr++){ int aa=mk==2?(int)min<ll>(m-1,t/De[i]):R()%m; if(tr>2000)aa=R()%m; if(plays[aa]>=De[i])continue; int vv=V[R()%V.size()]; if(pl[vv]||!isop(aa,vv))continue; if(v<0||(mk==1&&c[vv]>c[v])){a=aa;v=vv;} if(mk!=1||tr>30)break; }
      bool ex=v>=0; if(!ex) for(int vv:V){ if(pl[vv])continue; for(int aa=0;aa<m;aa++) if(plays[aa]<De[i]&&isop(aa,vv)){a=aa;v=vv;ex=true;break;} if(ex)break; }
      ck("an open pair exists",ex); if(!ex){puts("NO OPEN PAIR");break;}
      if(t%max<ll>(1,T[i]/40)==0||t==T[i]-1){ // full count of the open pairs that Maker may use, against the bound of the text
        vector<ull> ok(wd,0); ll free=0,op=0,nv=0; for(int aa=0;aa<m;aa++)if(plays[aa]<De[i]){ok[aa>>6]|=1ull<<(aa&63);free++;}
        for(int vv:V)if(!pl[vv]){nv++;for(int k=0;k<wd;k++)op+=__builtin_popcountll(ok[k]&~cl[(ll)vv*wd+k]);}
        ck("at least half of W_i may be used",2*free>=m); ck("free v >= N-m-T",nv>=N[i-1]-m-T[i]); ck("open >= allowed - old extra - t(q+1)",op>=nv*free-sumD-t*(q+1)); minOpenShare=min(minOpenShare,(double)op/(nv*free)); }
      int w=W[a]; t++; d[v]++;d[w]++;pl[v]=1;plays[a]++;playedv.push_back(v); vector<int>&NB=nb[a]; cl[(ll)v*wd+(a>>6)]|=1ull<<(a&63); // now closed for Maker (his own pair)
      left=q; if(real){ ll f=0; for(int x:NB) if(!yy.count(key(v,x))){f++; YYc(v,x);} forced+=f; ck("all threats answered (real game)",left>0||f<=q); }
      NB.push_back(v);
      bool below=D+q<(K+1)*m*q; // would one more turn of extra claims stay below the stop rule?
      auto spendW=[&](){ // rest at w: close pairs to vertices that Maker can still play, then outside
        for(int k=0;k<400&&left>0;k++)WV(a,V[R()%V.size()]); Wout(a,left); };
      auto spendWall=[&](){ while(left>0){int k=0;for(;k<200&&left>0;k++)WV(R()%m,V[R()%V.size()]);if(left>0&&k>=200){ll b=0;for(;b<400&&left>0;b++)WV(R()%m,V[R()%V.size()]);Wout(R()%m,min<ll>(left,8));}} };
      switch(br){
        case 0: spendW();break;                                                                       // all at w
        case 1: for(int aa=0;aa<m;aa++)WV(aa,v); Vout(v,left);break;                                  // all at v
        case 2: for(int aa=0;aa<m;aa++)WV(aa,v); spendW();break;                                      // v closed to all of W_i, rest at w
        case 3: spendWall();break;                                                                    // close pairs W x Y evenly
        case 4: if(below){Vout(v,(ll)floor(al*q)+1-e[v]);} for(int aa=0;aa<m;aa++)WV(aa,v); spendW();break;  // spoil played vertices v, as long as Maker does not stop
        case 5: if(below){for(int aa=0;aa<m;aa++)WV(aa,v); ll x=(ll)floor(al*q)-e[v]; Vout(v,x);} spendWall();break;   // every v as low as (3) allows
        case 6: while(left>0&&below&&playedv.size()>1){int k=0;for(;k<300&&left>0;k++)YYc(playedv[R()%playedv.size()],playedv[R()%playedv.size()]);if(k>=300)break;} spendW();break; // pairs of played v: count twice
        case 7: for(int b=0;b<m;b++)WWc(a,b); for(int x=0;x<m;x++)for(int b=0;b<x&&left>0;b++)WWc(x,b); spendW();break; // inside W_i: count twice
        case 8: break;                                                                                 // claims nothing (only threats)
        case 9: { while(left>0&&dq<m*(ll)V.size()){int aa=dq/V.size(),vv=V[dq%V.size()];WV(aa,vv);dq++;} spendW();break;}        // closes one w after the other completely
        case 10:{ while(left>0&&dq<m*(ll)V.size()){int vv=V[dq/m],aa=dq%m;WV(aa,vv);dq++;} spendW();break;}                      // closes one v after the other to W_i
        case 11: if(below){ while(left>0&&ptr<8*V.size()){int x=V[ptr%V.size()],y=V[R()%V.size()];YYc(x,y);ptr++;} } spendWall();break;  // closed pairs inside Y for later steps
        case 12: { ll x=R()%(q+1); Vout(v,x/3); left=min(left,q-x/2); if(R()&1)spendW();else spendWall(); break;}              // random mixture, not all claims used
        case 13: { ll x=left; left-=x; D+=x; break;}                                                   // everything outside: a reserve
      }
      if(br==8||br==12) left=0; totalClaims+=q; ll cW=0; if(t%64==0||D>=(K+1)*m*q||t==T[i]){for(int x:W)cW+=c[x];
        double zs=0;for(int x:W)zs+=d[x]-(double)c[x]/q; ck("claims at W_i <= tq-D+m^2/2",cW-cW0<=t*q-D+m*m/2); ck("sum of z over W_i grows by >= t-(tq-D+m^2/2)/q",zs-z0>=t-(t*(double)q-D+m*m/2.0)/q-1e-6); }
      if(D>=(K+1)*m*q){stopped=true;break;} }
    Dall.push_back(D); ck("D_i <= (K+1)mq+q",D<=(K+1)*m*q+q); for(int a=0;a<m;a++)ck("w was played at most Delta_i times",plays[a]<=De[i]);
    if(stopped)break; Wall.push_back(W);
    // ---- Y_i : the worst N_i of the allowed ones
    vector<int> good; ll badv=0; for(int v:playedv){ if(e[v]*A>q)badv++; else good.push_back(v);} ck("bad v <= 2D/(alpha q)",badv<=2.0*D*A/q+1e-9); ck("enough good v",(ll)good.size()>=N[i]); if((ll)good.size()<N[i]){printf("q=%lld Breaker %d step %d: only %zu good v, needed %lld: Y_i does not exist | FAILS 1\n",q,br,i,good.size(),N[i]);return 1;}
    for(int v:good) worstY=min(worstY,d[v]-(double)c[v]/q-i*(1-2*al)); for(int v:good) if(d[v]-(double)c[v]/q<i*(1-2*al)-1e-9) ck("(3) for the next step",false); ck("(3) for the next step",true);
    for(int a=0;a<m;a++)for(int v:nb[a])partnerOf[(ll)v*K+i-1]=W[a];
    sort(good.begin(),good.end(),[&](int a,int b){return c[a]>c[b];}); good.resize(min<ll>(good.size(),N[i])); Y=good;
  }
  // ---- choice of x, as in the text
  ll sumT=0;for(int i=1;i<=K;i++)sumT+=T[i]; ll A0=0;for(ll x:Dall)A0+=x; ck("A_0 <= K((K+1)mq+q)",A0<=K*((K+1)*m*q+q)); double Kd=K; ll Dmax=*max_element(De.begin(),De.end()); int x=-1; double zx=0,fx=0; ll p=0; double F0;
  if(stopped){ F0=2.0*(Dmax+1)*sumT*q; double s=0,sf=0; double best=-1e18; for(int a=0;a<m;a++){int w=W[a];double z=d[w]-(double)c[w]/q,f=0; for(int v:nb[a])f+=c[v]; for(int j=0;j<si-1;j++)f+=c[partnerOf[(ll)w*K+j]]; s+=z;sf+=f; if(z-m/F0*f>best){best=z-m/F0*f;x=w;zx=z;fx=f;} }
    avgW=s/m; ck("Case I: average z over W_i >= K+1-alpha/2",avgW>=K+1-al/2-1e-9); ck("Case I: sum f <= F",sf<=F0); ck("Case I: z(x)>=K-alpha/2",zx>=K-al/2-1e-9); ck("Case I: f(x)<=F z(x)/m",fx<=F0/m*zx+1e-6); p=si*m+1+(d[x]-(si-1)); }
  else { F0=2.0*Dmax*sumT*q; double sf=0,best=1e18; for(int v:Y){double f=0;for(int j=0;j<K;j++)f+=c[partnerOf[(ll)v*K+j]];sf+=f;if(f<best){best=f;x=v;fx=f;}} zx=d[x]-(double)c[x]/q; ck("Case II: sum <= 2 Delta claims",sf<=F0); ck("Case II: d=K, z>=K(1-2alpha)",d[x]==K&&zx>=K*(1-2*al)-1e-9); ck("Case II: A_1",fx<=F0/Y.size()+1e-6); p=K*m+1; }
  ck("claims <= q sum T_i",totalClaims<=sumT*q); ll fail=0;for(auto&k:F)fail+=k.second.second;
  printf("q=%lld al=1/%lld K=%d ct=%lld N0=%lld T=",q,A,K,ct,n0);for(int i=1;i<=K;i++)printf("%lld%s",T[i],i<K?",":"");printf(" | Breaker %2d Maker %d %s| case %s step %d | z(x)=%.3f Psi/q=%.3f d(x)=%d",br,mk,real?"REAL ":"",stopped?"I ":"II",si,zx,zx-d[x]*(double)d[x]/(2*q),d[x]);
  if(stopped)printf(" avg z(W)=%.3f",avgW); else printf(" min z-i(1-2al)=%.3f",worstY); printf(" | A_0/q^2=%.3f (bound %.3f) A_1/q=%.1f p=%lld | open share >= %.2f",(double)A0/q/q,K*((K+1)*m*q+q)/(double)(q*q),fx/q,p,minOpenShare); if(real)printf(" forced %lld",forced); printf(" | checks %zu FAILS %lld",F.size(),fail);
  for(auto&k:F)if(k.second.second)printf(" [%s %lld/%lld]",k.first.c_str(),k.second.second,k.second.first); puts(""); if(ac>9)for(auto&k:F)printf("   %-60s %lld\n",k.first.c_str(),k.second.first); }
