// Attack on the star lemma. A real board (pairs outside the centre x are stored), Breaker chooses his A claims before the star,
// then both play. For each Breaker: smallest slack s such that Maker (smallest waste first) wins from L = u(u+1)/2 + s open pairs at x.
// The lemma says that s = Gamma = 10 A^(2/3) is always enough. Usage: star_attack q d0 A...
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <set>
#include <algorithm>
#include <functional>
using namespace std; typedef long long ll;
struct Pre{ vector<vector<int>> H; vector<int> first; };   // H on the vertices 0..m-1 of the "bad" set; first: Breaker wants them in N early
struct Res{bool maker; ll waste,g;};
struct Game{
  int q,d0; const vector<vector<int>>&H; int m; vector<int> prio;   // prio: deletion order for Breaker among bad vertices (small = first)
  bool breakerTies; double gfrac; int gwhen;                        // free claims off the centre: share gfrac as long as L<=gwhen
  Res play(ll L){
    // vertices: 0..m-1 bad set, further L-m plain vertices (no claimed pair among them)
    if(L<m) return {false,0,0};
    ll plain=L-m; vector<int> w(m,0),st(m,0); vector<vector<int>> ex(m);
    set<pair<pair<int,int>,int>> byw;                               // (waste, tie) -> vertex, for Maker
    set<pair<int,int>> del;                                         // for Breaker's claims at x
    auto tie=[&](int v){return breakerTies?prio[v]:-prio[v];};
    vector<char> want(m,0);
    for(int v=0;v<m;v++){byw.insert({{0,tie(v)},v});del.insert({prio[v],v});}
    int d=d0; ll W=0,G=0; int nplain=0; vector<int> N;              // N: bad vertices that are neighbours of x
    vector<int> plainw;                                             // waste of plain vertices is always 0
    while(true){
      ll R=plain+(ll)byw.size(); if(R==0) return {false,W,G};
      int v=-1; 
      if(plain>0 && (byw.empty()||byw.begin()->first.first>0||!breakerTies)) {plain--;nplain++;}
      else { v=byw.begin()->second; if(breakerTies&&byw.begin()->first.first>0&&plain>0){v=-1;plain--;} }
      int waste=0;
      if(v>=0){ waste=w[v]; byw.erase({{w[v],tie(v)},v}); del.erase({prio[v],v}); st[v]=1;
        for(int u:H[v]) if(!st[u]){ byw.erase({{w[u],tie(u)},u}); w[u]++; byw.insert({{w[u],tie(u)},u}); }
        N.push_back(v); }
      W+=waste; int thr=d-waste; if(thr>q) return {true,W,G};
      int fr=q-thr; d++;
      ll Rn=plain+(ll)byw.size();
      if(gfrac>0 && Rn<=gwhen && Rn>0){                             // raise the waste of the vertices that stay longest, evenly
        int g=min<ll>(fr,(ll)(gfrac*fr)); 
        // plain vertices are turned into bad ones only through byw; use bad vertices with largest prio and least waste
        while(g>0&&!byw.empty()){ auto it=byw.begin(); int u=it->second; if(w[u]>=d) break; auto k=*it; byw.erase(it); w[u]++; k.first.first++; byw.insert(k); g--; fr--; G++; }
      }
      ll t=min<ll>(fr,plain); plain-=t; fr-=t;
      while(fr>0&&!del.empty()){ int u=del.begin()->second; del.erase(del.begin()); byw.erase({{w[u],tie(u)},u}); st[u]=2; fr--; }
    }
  }
};
int main(int c,char**a){
  int q=atoi(a[1]),d0=atoi(a[2]);
  printf("q=%d d0=%d   columns: Breaker, ties, smallest slack with which Maker wins, slack/A^(2/3), slack/Gamma, waste\n",q,d0);
  for(int ai=3;ai<c;ai++){ ll A=atoll(a[ai]); double Ga=10*pow(A,2./3); ll u=q+1-d0; ll base=u*(u+1)/2;
    double best=0; char bn[200]="";
    auto test=[&](const char*nm,vector<vector<int>>&H,vector<int>&prio,double gf,int gw,bool show){
      ll e=0; for(auto&x:H) e+=x.size(); if(e/2>A){printf("too many edges %s\n",nm);exit(1);}
      for(int bt=0;bt<2;bt++){ Game G{q,d0,H,(int)H.size(),prio,(bool)bt,gf,gw};
        ll lo=0,hi=(ll)Ga*3+10; while(lo<hi){ll mid=(lo+hi)/2; if(G.play(base+mid).maker)hi=mid; else lo=mid+1;}
        Res r=G.play(base+lo-1);
        double x=lo/pow(A,2./3);
        if(show) printf("  %-34s ties %s  slack %6lld  %.3f  %.3f  waste %lld g %lld\n",nm,bt?"Breaker":"Maker  ",lo,x,lo/Ga,r.waste,r.g);
        if(x>best){best=x;snprintf(bn,200,"%s, ties %s",nm,bt?"Breaker":"Maker");}
      } };
    printf("A=%lld  Gamma=%.0f\n",A,Ga);
    char nm[160];
    // cliques
    for(int k:{1,2,4,8,32}){ int s=(int)((1+sqrt(1+8.*A/k))/2); vector<vector<int>>H(s*k); vector<int>p(s*k);
      for(int b=0;b<k;b++)for(int i=0;i<s;i++){p[b*s+i]=b*s+i; for(int j=0;j<s;j++)if(i!=j)H[b*s+i].push_back(b*s+j);}
      for(double gf:{0.,.1,.3,.6}) {snprintf(nm,160,"%d clique(s) of %d, g %.1f",k,s,gf); test(nm,H,p,gf,2*s*k,k==1&&gf<.2);} }
    // complete bipartite a x b with b=A/a : a-part should enter N first
    double cb=pow(A,1./3); double b1=0;(void)b1;
    for(double f:{.25,.35,.5,.7,1.,1.4,2.,2.8,4.,6.}){ int aa=max(1,(int)(cb*f)); int b=A/aa; vector<vector<int>>H(aa+b); vector<int>p(aa+b);
      for(int i=0;i<aa;i++){p[i]=-aa+i; for(int j=0;j<b;j++){H[i].push_back(aa+j);H[aa+j].push_back(i);}}
      for(int j=0;j<b;j++)p[aa+j]=j;
      // the a-part must not be deleted by Breaker: give it a high deletion number but first tie; done by two priorities (see below)
      for(int i=0;i<aa;i++)p[i]=1000000+i;                          // never deleted, ties Maker: taken first
      for(double gf:{0.,.1,.3}){snprintf(nm,160,"K_{%d,%d}, g %.1f",aa,b,gf); test(nm,H,p,gf,2*b,gf==0&&(f==1||f==.5||f==2));}
      for(int i=0;i<aa;i++)p[i]=-1000000+i;                         // ties Breaker: taken first (deleted first only after the plain ones are gone)
      for(double gf:{0.,.1,.3}){snprintf(nm,160,"K_{%d,%d}*, g %.1f",aa,b,gf); test(nm,H,p,gf,2*b,gf==0&&(f==1||f==.5||f==2));} }
    // half graphs / power profiles: vertex number r from the end has min(aa, beta*r^e) closed pairs to the a-part
    for(double e:{.25,.5,.75,1.}) for(double be:{.3,.5,.8,1.2,2.,3.,5.}){ vector<int> prof; ll s=0; for(int r=1;;r++){ll wv=(ll)floor(be*pow(r,e)); if(s+wv>A||r>400000)break; s+=wv; prof.push_back(wv);} 
      if(prof.empty())continue; int aa=*max_element(prof.begin(),prof.end()); if(aa==0||aa>q)continue; int b=prof.size(); vector<vector<int>>H(aa+b); vector<int>p(aa+b);
      for(int i=0;i<aa;i++)p[i]=-1000000+i; 
      for(int r=0;r<b;r++){p[aa+r]=b-r; for(int i=0;i<prof[r];i++){H[i].push_back(aa+r);H[aa+r].push_back(i);}}
      snprintf(nm,160,"profile %.1f r^%.2f (a=%d,b=%d)",be,e,aa,b); test(nm,H,p,0,0,false); }
    printf("  BEST for Breaker: %s : slack = %.3f A^(2/3) = %.3f Gamma\n",bn,best,best/10); fflush(stdout);
  }
}
