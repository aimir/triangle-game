// Exact solver for the (1:q) Maker-Breaker triangle game on K_n (Maker moves first).
// Proof search with relevance sets:
//   win(M,B) = Maker to move wins; returns R such that Maker still wins if Breaker
//   additionally owns any edge set disjoint from R.  Breaker's free edges need only hit R.
// budget mode: Breaker may bank unused edges (state additionally carries the bank).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned __int128 u128; typedef unsigned long long u64;
int n,q; bool bankmode=false; int E; int id[16][16]; int eu[128],ev[128];
static inline int ctz(u128 x){u64 l=(u64)x; return l?__builtin_ctzll(l):64+__builtin_ctzll((u64)(x>>64));}
static inline int pc(u128 x){return __builtin_popcountll((u64)x)+__builtin_popcountll((u64)(x>>64));}
#define BIT(i) (((u128)1)<<(i))
struct G{ unsigned m[16]; unsigned b[16]; };
u128 ALL;
void toG(u128 M,u128 B,G&g){ memset(&g,0,sizeof g); while(M){int e=ctz(M);M&=M-1;g.m[eu[e]]|=1u<<ev[e];g.m[ev[e]]|=1u<<eu[e];}
  while(B){int e=ctz(B);B&=B-1;g.b[eu[e]]|=1u<<ev[e];g.b[ev[e]]|=1u<<eu[e];}}
// normalise: any edge (free or Maker) in no Breaker-free triangle is dead -> give to Breaker
void norm(u128&M,u128&B){ G g; unsigned full=(1u<<n)-1; bool ch=true; toG(M,B,g);
  while(ch){ch=false; u128 X=ALL&~B; while(X){int e=ctz(X);X&=X-1;int u=eu[e],v=ev[e];
      unsigned c=full&~g.b[u]&~g.b[v]&~(1u<<u)&~(1u<<v);
      if(!c){B|=BIT(e);M&=~BIT(e);g.b[u]|=1u<<v;g.b[v]|=1u<<u;g.m[u]&=~(1u<<v);g.m[v]&=~(1u<<u);ch=true;}}}}
// canonical form by colour refinement + individualisation (search all cells' first non-singleton)
struct Canon{ G g; u128 bestM,bestB; int bestp[16]; bool have; long leaves;
  void refine(int*c){ // c: colour of each vertex, make equitable
    for(;;){ vector<pair<vector<int>,int>> s(n); int k=0; for(int i=0;i<n;i++)k=max(k,c[i]+1);
      for(int i=0;i<n;i++){vector<int> t(1+2*k,0);t[0]=c[i];for(int j=0;j<n;j++)if(j!=i){if(g.m[i]>>j&1)t[1+2*c[j]]++;else if(g.b[i]>>j&1)t[2+2*c[j]]++;}s[i]={t,i};}
      sort(s.begin(),s.end());int nk=0;int nc[16];for(int i=0;i<n;i++){if(i&&s[i].first!=s[i-1].first)nk++;nc[s[i].second]=nk;}
      nk++; memcpy(c,nc,sizeof(int)*n); if(nk==k)return; }}
  void rec(int*c0){ int c[16];memcpy(c,c0,sizeof c);refine(c); int cnt[16]={0};for(int i=0;i<n;i++)cnt[c[i]]++;
    int t=-1;for(int i=0;i<n;i++)if(cnt[i]>1){t=i;break;}
    if(t<0){leaves++;u128 m=0,b=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){int e=id[c[i]][c[j]];if(g.m[i]>>j&1)m|=BIT(e);else if(g.b[i]>>j&1)b|=BIT(e);}
      if(!have||m<bestM||(m==bestM&&b<bestB)){have=true;bestM=m;bestB=b;memcpy(bestp,c,sizeof(int)*n);}return;}
    // twins: if all vertices of the cell are mutually interchangeable, one branch suffices
    vector<int> cell;for(int i=0;i<n;i++)if(c[i]==t)cell.push_back(i);
    bool tw=true; for(size_t a=1;a<cell.size()&&tw;a++){int x=cell[0],y=cell[a];unsigned mk=~((1u<<x)|(1u<<y));if((g.m[x]&mk)!=(g.m[y]&mk)||(g.b[x]&mk)!=(g.b[y]&mk))tw=false;}
    for(size_t a=0;a<cell.size();a++){int d[16];for(int i=0;i<n;i++)d[i]=2*c[i]+1;d[cell[a]]--; // compress
      vector<int> v(d,d+n);sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());for(int i=0;i<n;i++)d[i]=lower_bound(v.begin(),v.end(),d[i])-v.begin();
      rec(d); if(tw)break;}}
  void run(u128 M,u128 B){toG(M,B,g);have=false;leaves=0;int c[16]={0};rec(c);} };
struct Key{u128 m,b;int k;bool operator==(const Key&o)const{return m==o.m&&b==o.b&&k==o.k;}};
struct KH{size_t operator()(const Key&k)const{u64 h=(u64)k.m*0x9E3779B97F4A7C15ULL^(u64)(k.m>>64)*0xC2B2AE3D27D4EB4FULL^(u64)k.b*0x165667B19E3779F9ULL^(u64)(k.b>>64)*0x27D4EB2F165667C5ULL^(u64)k.k*1099511628211ULL;h^=h>>29;h*=0xBF58476D1CE4E5B9ULL;h^=h>>32;return h;}};
unordered_map<Key,pair<bool,u128>,KH> TT; long nodes=0; double tlim=1e18; clock_t t0;
u128 perm(u128 R,const int*p){u128 r=0;while(R){int e=ctz(R);R&=R-1;r|=BIT(id[p[eu[e]]][p[ev[e]]]);}return r;}
struct Timeout{};
bool win(u128 M,u128 B,int bank,u128&R);
// Breaker has k free edges to place, Maker graph M; true if Maker wins against all placements
bool allB(u128 M,u128 B,int k,u128&R){ u128 r; 
  if(!win(M,B,bankmode?k:0,r)) return false; R|=r; if(k==0) return true;
  // Breaker must claim something in r (in bank mode, keeping k edges banked was the call above)
  u128 X=r&~M&~B; u128 done=0; 
  // order: edges with largest Maker degree sum first
  int dg[16]={0};{u128 Y=M;while(Y){int e=ctz(Y);Y&=Y-1;dg[eu[e]]++;dg[ev[e]]++;}}
  vector<pair<int,int>> o;while(X){int e=ctz(X);X&=X-1;o.push_back({-(dg[eu[e]]+dg[ev[e]]),e});}sort(o.begin(),o.end());
  for(auto&pr:o){int e=pr.second;u128 r2=0; if(!allB(M,B|BIT(e),k-1,r2)) return false; R|=r2&~BIT(e); R|=BIT(e);}
  return true; }
bool win(u128 M0,u128 B0,int bank,u128&R){ u128 M=M0,B=B0;norm(M,B); R=0; if((ALL&~B)==0) return false;
  Canon C;C.run(M,B); Key key{C.bestM,C.bestB,bank}; int*p=C.bestp;int inv[16];for(int i=0;i<n;i++)inv[p[i]]=i;
  auto it=TT.find(key); if(it!=TT.end()){ if(!it->second.first)return false; R=perm(it->second.second,inv); return true;}
  if((++nodes&1023)==0 && double(clock()-t0)/CLOCKS_PER_SEC>tlim) throw Timeout();
  G g;toG(M,B,g); u128 U=ALL&~M&~B; bool res=false; u128 best=0;
  // candidate Maker moves with threat counts
  struct Cd{int th;int e;u128 T;}; vector<Cd> cd; u128 X=U; set<vector<int>> seen;
  while(X&&!res){int e=ctz(X);X&=X-1;int u=eu[e],v=ev[e]; if(g.m[u]&g.m[v]){res=true;int w=__builtin_ctz(g.m[u]&g.m[v]);best=BIT(e)|BIT(id[u][w])|BIT(id[v][w]);break;}
    u128 T=0;unsigned a=g.m[u]&~g.b[v];while(a){int w=__builtin_ctz(a);a&=a-1;T|=BIT(id[v][w]);}a=g.m[v]&~g.b[u];while(a){int w=__builtin_ctz(a);a&=a-1;T|=BIT(id[u][w]);}
    cd.push_back({pc(T),e,T});}
  if(!res){ sort(cd.begin(),cd.end(),[](const Cd&a,const Cd&b){return a.th>b.th;}); set<pair<u64,pair<u64,pair<u64,u64>>>> tried;
    int cap=q+bank;
    for(auto&c:cd){ u128 M2=M|BIT(c.e); if(c.th>cap){u128 T=c.T;u128 r=BIT(c.e);for(int i=0;i<=cap;i++){int e=ctz(T);T&=T-1;r|=BIT(e);}res=true;best=r;break;}
      Canon D;D.run(M2,B); auto k=make_pair((u64)D.bestM,make_pair((u64)(D.bestM>>64),make_pair((u64)D.bestB,(u64)(D.bestB>>64)))); if(!tried.insert(k).second)continue;
      u128 r=0; if(allB(M2,B|c.T,cap-c.th,r)){res=true;best=(r|BIT(c.e)|c.T);break;} } 
    if(res){ // relevance must also contain the Maker edges' existence (they are fixed) -> only free edges matter
      best&=U; } }
  else best&=U;
  TT[key]={res,res?perm(best,p):(u128)0}; R=best; return res; }
int main(int c,char**v){ n=atoi(v[1]);q=atoi(v[2]);if(c>3)bankmode=atoi(v[3]);if(c>4)tlim=atof(v[4]); E=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){id[i][j]=id[j][i]=E;eu[E]=i;ev[E]=j;E++;}
  ALL=(BIT(E)-1); t0=clock(); u128 R; try{ bool w=win(0,0,0,R); printf("n=%d q=%d %s: %s  nodes=%ld tt=%zu t=%.1fs\n",n,q,bankmode?"BANK":"orig",w?"MAKER":"BREAKER",nodes,TT.size(),double(clock()-t0)/CLOCKS_PER_SEC);}catch(Timeout&){printf("n=%d q=%d %s: timeout nodes=%ld tt=%zu\n",n,q,bankmode?"BANK":"orig",nodes,TT.size());} }
