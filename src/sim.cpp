// Heuristic simulation of the ORIGINAL (no banking) game. Evidence only, not proof.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
const int N=400,W=(N+63)/64; int n=N,q; mt19937 rng;
struct S{ u64 m[N][W],un[N][W]; int dm[N],db[N],du[N]; 
 void init(){memset(this,0,sizeof *this);for(int i=0;i<N;i++){for(int j=0;j<N;j++)if(i!=j)un[i][j>>6]|=1ull<<(j&63);du[i]=N-1;}}
 bool U(int a,int b)const{return un[a][b>>6]>>(b&63)&1;}
 void rem(int a,int b){un[a][b>>6]&=~(1ull<<(b&63));un[b][a>>6]&=~(1ull<<(a&63));du[a]--;du[b]--;}
 void mk(int a,int b){rem(a,b);m[a][b>>6]|=1ull<<(b&63);m[b][a>>6]|=1ull<<(a&63);dm[a]++;dm[b]++;}
 void br(int a,int b){rem(a,b);db[a]++;db[b]++;}
 int th(int a,int b)const{int s=0;for(int k=0;k<W;k++)s+=__builtin_popcountll(m[a][k]&un[b][k])+__builtin_popcountll(m[b][k]&un[a][k]);return s;} } s;
template<class F> void each(const u64*r,F f){for(int k=0;k<W;k++){u64 x=r[k];while(x){f(k*64+__builtin_ctzll(x));x&=x-1;}}}
double def(int v){double d=s.dm[v];return q*d-d*(d+1)/2-s.db[v];}
int bmode; // 0: GS-style (max deficit, max deficit). 1: partner = highest Maker degree. 2: as 1, but urgent pairs (th close to q) first
double frac_forced;
bool breaker(int a,int b){ // returns false if cannot close all threats
 vector<pair<int,int>> T; each(s.m[a],[&](int x){if(x!=b&&s.U(x,b))T.push_back({x,b});}); each(s.m[b],[&](int x){if(x!=a&&s.U(x,a))T.push_back({x,a});});
 int k=q; if((int)T.size()>k)return false; for(auto&t:T){s.br(t.first,t.second);k--;}
 if(bmode==2){ // urgent: unclaimed pairs that would give > q threats after one more Maker edge
  vector<int> hi;for(int i=0;i<N;i++)if(s.du[i]&&s.dm[i]*2>=q-2)hi.push_back(i); vector<array<int,3>> L;
  for(int u:hi)each(s.un[u],[&](int w){if(s.dm[u]+s.dm[w]>=q&&(s.dm[w]*2<q-2||u<w)){int t=s.th(u,w);if(t>=q-1)L.push_back({-t,u,w});}});
  sort(L.begin(),L.end());for(auto&l:L){if(!k)break;if(s.U(l[1],l[2])){s.br(l[1],l[2]);k--;}} }
 while(k>0){int u=-1;double bd=-1e18;for(int i=0;i<N;i++)if(s.du[i]){double d=def(i);if(d>bd){bd=d;u=i;}} if(u<0)break;
  int w=-1;double bw=-1e18;each(s.un[u],[&](int x){double v=bmode?s.dm[x]*1e4+def(x):def(x);if(v>bw){bw=v;w=x;}}); s.br(u,w);k--;}
 return true;}
int mmode;double hfrac,lev; vector<int> H;vector<char> inH;
bool maxth(int&a,int&b){int best=-1;static vector<int> o;o.clear();for(int i=0;i<N;i++)if(s.du[i])o.push_back(i);sort(o.begin(),o.end(),[](int x,int y){return s.dm[x]>s.dm[y];});
 for(size_t i=0;i<o.size();i++){int u=o[i];if(2*s.dm[u]<best)break;each(s.un[u],[&](int w){if(s.dm[w]<=s.dm[u]&&s.dm[u]+s.dm[w]>best){int t=s.th(u,w);if(t>best){best=t;a=u;b=w;}}});}return best>=0;}
bool maker(int&a,int&b){ 
 if(mmode==0){ // sequential stars: highest-degree live centre, freshest leaf
  int u=-1;for(int i=0;i<N;i++)if(s.du[i]&&(u<0||s.dm[i]>s.dm[u]))u=i;if(u<0)return false;int w=-1;each(s.un[u],[&](int x){if(w<0||s.dm[x]<s.dm[w])w=x;});a=u;b=w;
  int c=-1,d=-1;if(s.dm[u]*2>=q&&maxth(c,d)&&s.th(c,d)>q){a=c;b=d;}return true;}
 // levelled attack: raise H to lev*q (mode1: edges inside H, few already-claimed threats; mode2: H to fresh outside leaves), then maximise threats
 int L=(int)(lev*q); int u=-1;for(int i:H)if(s.dm[i]<L&&s.du[i]&&(u<0||s.dm[i]<s.dm[u]))u=i;
 if(u>=0){int w=-1;double bw=-1e18;each(s.un[u],[&](int x){bool ok=mmode==1?(inH[x]&&s.dm[x]<L):!inH[x];if(!ok)return;double v=mmode==1?-s.dm[x]*50+s.th(u,x):-s.dm[x];if(v>bw){bw=v;w=x;}});
  if(w>=0){a=u;b=w;return true;}}
 return maxth(a,b);}
bool play(){s.init();vector<int>p(N);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),rng);H.assign(p.begin(),p.begin()+(int)(hfrac*N));inH.assign(N,0);for(int i:H)inH[i]=1;
 int a,b;while(maker(a,b)){s.mk(a,b);if(!breaker(a,b))return true;}return false;} // true = Maker wins
int main(int c,char**v){bmode=atoi(v[1]);const char*nm[]={"GS greedy","partner=max Maker deg","+urgent pairs"};
 for(q=26;q<=34;q++){rng.seed(1);string won;int k=0,t=0;mmode=0;hfrac=0;lev=0;t++;if(play()){k++;won+=" star";}
  for(mmode=1;mmode<=2;mmode++)for(double h:{.15,.3,.5,.7,.9})for(double l:{.3,.42,.48}){hfrac=h;lev=l;t++;if(play()){k++;char z[40];sprintf(z," %s%.2f/%.2f",mmode==1?"in":"out",h,l);won+=z;}}
  printf("B=%-22s q=%d q^2/n=%.2f Maker wins %d/%d:%s\n",nm[bmode],q,q*q/(double)N,k,t,won.c_str());fflush(stdout);}}
