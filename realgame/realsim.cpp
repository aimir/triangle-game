// REAL game, n vertices, Breaker q=ceil(sqrt(beta n)) per turn. Maker follows a typed schedule and picks partners by ACTUAL threat counts.
// Breaker: all threats; cleaning (<=eps q claims on pairs at u,v with >=thc q threats); the rest by rule L (type of the partner, half at each end),
// U (uniform at the two ends, half each) or G (star-danger rule of pfluid.h on the measured type statistics, uniformly random open pair of the chosen class pair).
// usage: key=value  n beta br=L|U|G mk=star|attack3|KL|steer|H seed eps thc lam blk pick
#include "pfluid.h"
#include <sys/mman.h>
map<string,string>ARG;db P(const char*k,db d){auto i=ARG.find(k);return i==ARG.end()?d:atof(i->second.c_str());}string PS(const char*k,string d){auto i=ARG.find(k);return i==ARG.end()?d:i->second;}
mt19937_64 R;typedef int16_t i16;int n,q;uint8_t*S;i16*A;vector<vector<int>>N;vector<int>ty,deg_,open_;St F;vector<vector<int>>V;long cnt[KM][KM],Ed[KM][KM];
template<class T>T*big(size_t c){return (T*)mmap(0,c*sizeof(T),PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);}
#define s_(a,b) S[(size_t)(a)*n+(b)]
#define a_(a,b) A[(size_t)(a)*n+(b)]   // |N(a) cap U_b|
int Th(int a,int b){return a_(a,b)+a_(b,a);}
void gone(int x,int y){for(int u:N[x])a_(u,y)--;for(int u:N[y])a_(u,x)--;open_[x]--;open_[y]--;int a=ty[x],b=ty[y];cnt[a][b]--;if(a!=b)cnt[b][a]--;}
void br(int x,int y){s_(x,y)=s_(y,x)=2;gone(x,y);}
void mk(int x,int y){s_(x,y)=s_(y,x)=1;gone(x,y);for(int w=0;w<n;w++){if(!s_(y,w))a_(x,w)++;if(!s_(x,w))a_(y,w)++;}N[x].push_back(y);N[y].push_back(x);deg_[x]++;deg_[y]++;int a=ty[x],b=ty[y];Ed[a][b]++;if(a!=b)Ed[b][a]++;}
bool randopen(const vector<int>&X,const vector<int>&Y,int&x,int&y){if(X.empty()||Y.empty())return false;for(int t=0;t<300;t++){x=X[R()%X.size()];y=Y[R()%Y.size()];if(!s_(x,y))return true;}
 vector<pair<int,int>>c;size_t o=R()%X.size();for(size_t i=0;i<X.size()&&c.size()<400;i++){int a=X[(i+o)%X.size()];for(int b:Y)if(!s_(a,b))c.push_back({a,b});}if(c.empty())return false;auto z=c[R()%c.size()];x=z.first;y=z.second;return true;}
int main(int c,char**v){for(int i=1;i<c;i++){string s=v[i];auto p=s.find('=');ARG[s.substr(0,p)]=s.substr(p+1);}n=P("n",4000);db beta=P("beta",2.1);q=ceil(sqrt(beta*n)-1e-9);R.seed((long)P("seed",1));string rule=PS("br","L"),mkn=PS("mk","star");db eps=P("eps",.03),thc=P("thc",.9);
 vector<db>m;vector<Pl>p;vector<int>pk;int fi=0,fj=1; // pk: how Maker picks the partner: +1 most threats, -1 fewest, 0 any (always among low-degree partners)
 auto add=[&](int a,int b,db l,int k){p.push_back({a,b,l});pk.push_back(k);};
 if(mkn=="star"){m={P("mi",.002),0};add(1,2,1.2,1);fj=1;}
 if(mkn=="twostar"){m={P("m1",.0147),P("m2",.005),0};add(3,6,1.2,1);fi=1;fj=2;} // the schedule that beats rule 1c in P
 if(mkn=="H"){db h=P("h",.1);m={h,0};add(1,1,P("s",.3),1);add(1,3,1.2,1);}
 if(mkn=="KL"){m={P("mi",.002),P("k",.5),0};add(2,5,P("s",.33),(int)P("k1",0));add(1,2,1.2,1);}
 if(mkn=="steer"){m={P("mi",.02),P("mi",.02),P("r",.46),0};add(3,4,P("x",.268),1);add(1,1,.2,1);add(2,2,.2,1);add(1,8,.6,1);add(2,8,.6,1);}
 if(mkn=="attack3"){db mI=P("mI",.17),mJ=P("mJ",.05),pI=P("pI",.62),pJ=P("pJ",.76),mk=P("mk",.01),x=P("x",.62),mi=P("mi",.0015);m={mi,mi,mI,mk,mk,mJ,mk,mk,0};int k1=(int)P("k1",0);
  for(int z=0;z<2;z++){int b=2+3*z;db Q=z?pJ:pI,t0=1-Q;db l1=min(Q,1-(t0+(x-t0)*.25)),l2=min(Q,1-(t0+(x-t0)*.75));add(7<<b,0x100,l2,k1);add(3<<b,0x100,l1-l2,k1);add(1<<b,0x100,Q-l1,k1);}
  for(int z=0;z<2;z++){int b=2+3*z;db Q=z?pJ:pI,t0=1-Q;add(1<<z,1<<b,t0,1);add(1<<z,2<<b,(x-t0)/2,1);add(1<<z,4<<b,(x-t0)/2,1);}}
 int K=m.size();ty.assign(n,K-1);{vector<int>o(n);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),R);int i=0;db t=0;for(int k=0;k+1<K;k++){int ck=max(2,(int)round(m[k]*n));while(ck--)ty[o[i++]]=k;}}
 V.resize(K);for(int i=0;i<n;i++)V[ty[i]].push_back(i);db ms[KM];for(int k=0;k<K;k++)ms[k]=V[k].size()/(db)n;
 S=big<uint8_t>((size_t)n*n);A=big<i16>((size_t)n*n);N.resize(n);deg_.assign(n,0);open_.assign(n,n-1);for(int i=0;i<n;i++)s_(i,i)=3;for(int a=0;a<K;a++)for(int b=0;b<K;b++)cnt[a][b]=a==b?(long)V[a].size()*(V[a].size()-1)/2:(long)V[a].size()*V[b].size();
 F.init(K,beta*(1-eps),ms);F.rule=1;F.lam=P("lam",150);F.clean=P("mclean",.95);F.chunks=12;int blk=P("blk",max(5,n/150));bool lost=false;long turns=0;int maxS=0;db maxTyp=0;vector<array<db,3>>dist;db distsum=0;long since=blk;db avfree=.5*q;vector<vector<int>>G;long cleaned=0;
 auto sync=[&]{for(int a=0;a<K;a++)for(int b=0;b<K;b++){db na=V[a].size(),nb=V[b].size();F.d[a][b]=Ed[a][b]*(db)n/(na*nb*q)*(a==b?2:1);F.W[a][b]=a==b?cnt[a][a]/max(1.,na*(na-1)/2):cnt[a][b]/(na*nb);if(F.W[a][b]<=0)F.W[a][b]=0;}};
 auto rclaim=[&](int gx,int gy)->bool{int x,y;if(!randopen(G[gx],G[gy],x,y))return false;db o=0;for(int a=0;a<K;a++)for(int b=a;b<K;b++)if((F.g[a]==gx&&F.g[b]==gy)||(F.g[a]==gy&&F.g[b]==gx))o+=cnt[a][b];db f=1-1/max(1.,o);for(int a=0;a<K;a++)for(int b=0;b<K;b++)if((F.g[a]==gx&&F.g[b]==gy)||(F.g[a]==gy&&F.g[b]==gx))F.F[a][b]*=f;br(x,y);return true;};
 auto lev=[&](int k){db s=0;for(int u:V[k])s+=deg_[u];return s/V[k].size()/q;};
 auto report=[&](const char*t){sync();db T[KM][KM],W[KM][KM];F.Tm(T);F.Tm(W,true);printf("%-12s turns %6ld maxS/q %.3f lost %d |",t,turns,maxS/(db)q,lost);for(int k=0;k<K;k++)printf(" %.2f",lev(k));if(fj<K){int b=0,cc=0;db av=0;for(int i:V[fi])for(int j:V[fj])if(i!=j&&!s_(i,j)){int t=Th(i,j);b=max(b,t);av+=t;cc++;}printf(" | final pairs: open %.2f, S/q max %.3f mean %.3f",cc/(db)(V[fi].size()*V[fj].size()),b/(db)q,cc?av/cc/q:0.);}
  db sd=0;db o[KM];int cn,se[KM];int bi=0,bk=0;for(int i=0;i<K;i++){F.SD(i,T,o,cn,se);for(int x=0;x<cn;x++){db X=0;for(int k=0;k<K;k++)if(se[x]>>k&1)X+=F.m[k]*F.W[i][k];if(X>.02&&o[x]>sd)sd=o[x],bi=i,bk=se[x];}}printf(" | type SD %.3f (%d,%x)",sd,bi,bk);puts("");fflush(stdout);};
 for(size_t z=0;z<p.size()&&!lost;z++){auto&w=p[z];F.regroup(w.A,w.B);int gn=F.ngroups();G.assign(gn,{});for(int i=0;i<n;i++)G[F.g[ty[i]]].push_back(i);since=blk;vector<int>X;for(int k=0;k<K;k++)if(w.A>>k&1)for(int u:V[k])X.push_back(u);vector<int>st(n);for(int i=0;i<n;i++)st[i]=deg_[i];vector<char>dead(n,0);
  db goal=w.amt*q;long hB=0,cB=0;while(!lost){int x=-1;for(int u:X)if(!dead[u]&&deg_[u]-st[u]<goal&&(x<0||deg_[u]-st[u]<deg_[x]-st[x]||(deg_[u]-st[u]==deg_[x]-st[x]&&R()%2)))x=u;if(x<0)break;
   // partner: open, type in B, among those of low degree gain (within slack of the minimum), best by actual threats
   int lo=1<<30;for(int y=0;y<n;y++)if(!s_(x,y)&&(w.B>>ty[y]&1))lo=min(lo,deg_[y]-st[y]);if(lo==1<<30){dead[x]=1;continue;}int sl=(int)P("slack",.03*q);int y=-1;db bs=-1e9;for(int u=0;u<n;u++)if(!s_(x,u)&&(w.B>>ty[u]&1)&&deg_[u]-st[u]<=lo+sl){int t=Th(x,u);if(t>q){y=u;break;}db sc=pk[z]*t+1e-3*(R()%900);if(sc>bs)bs=sc,y=u;}
   int t=Th(x,y);maxS=max(maxS,t);if(t>q){lost=true;break;}
   vector<pair<int,int>>f;for(int u:N[x])if(!s_(u,y))f.push_back({u,y});for(int u:N[y])if(!s_(u,x))f.push_back({u,x});mk(x,y);turns++;for(auto&e:f)br(e.first,e.second);int k=q-(int)f.size();avfree=.98*avfree+.02*k;
   {int cl=min(k,(int)(eps*q));vector<array<int,3>>r;for(int e:{x,y})for(int u=0;u<n;u++)if(!s_(e,u)){int t=Th(e,u);if(t>=thc*q)r.push_back({-t,e,u});}sort(r.begin(),r.end());for(auto&e:r){if(cl<=0)break;if(!s_(e[1],e[2])){br(e[1],e[2]);cl--;k--;cleaned++;}}}
   if(rule=="G"){if(since>=blk){since=0;sync();St H=F;H.hook=nullptr;H.lg=&dist;dist.clear();H.freeclaims(H.g[ty[x]],H.g[ty[y]],max(1.,avfree)*blk/((db)n*n));distsum=0;for(auto&e:dist)distsum+=e[2];if(P("dbg",0)>0){printf("  t%ld x-lev %.2f avfree/q %.2f SDa0 ",turns,lev(ty[x]),avfree/q);db T[KM][KM];F.Tm(T);printf("%.3f |",F.SDa(0,T));map<pair<int,int>,db>M;for(auto&e:dist)M[{(int)e[0],(int)e[1]}]+=e[2]/distsum;for(auto&z:M)printf(" (%d,%d) %.2f",z.first.first,z.first.second,z.second);puts("");}}
    since++;while(k>0&&distsum>0){db u=distsum*((R()>>11)*0x1p-53);size_t i=0;while(i+1<dist.size()&&u>dist[i][2])u-=dist[i++][2];if(!rclaim(dist[i][0],dist[i][1])){distsum-=dist[i][2];dist.erase(dist.begin()+i);if(dist.empty())break;continue;}k--;}}
   if(rule=="L"){int gx=F.g[ty[x]],gy=F.g[ty[y]];int h=k/2;vector<int>a1{x},b1{y};for(int e=0;e<k;e++){int a,b;bool ok=e<h?randopen(a1,G[gy],a,b):randopen(b1,G[gx],a,b);if(!ok)ok=e<h?randopen(b1,G[gx],a,b):randopen(a1,G[gy],a,b);if(!ok)break;br(a,b);}}
   if(rule=="U"){vector<int>al(n);iota(al.begin(),al.end(),0);vector<int>a1{x},b1{y};int h=k/2;for(int e=0;e<k;e++){int a,b;bool ok=e<h?randopen(a1,al,a,b):randopen(b1,al,a,b);if(!ok)ok=e<h?randopen(b1,al,a,b):randopen(a1,al,a,b);if(!ok)break;br(a,b);}}
  }
  char bf[64];snprintf(bf,64,"%x-%x",w.A,w.B);report(bf);}
 printf("RESULT n %d q %d beta %.4f mk %s br %s seed %d : %s maxS/q %.3f cleaned %ld\n",n,q,q*(db)q/n,mkn.c_str(),rule.c_str(),(int)P("seed",1),lost?"MAKER WINS":"no win",maxS/(db)q,cleaned);}
