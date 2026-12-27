// Check 3: abstract game of Lemma 'pot'. usage: c3_pot n q eps lambda maker seed gmode
// Turn: Maker claims an unclaimed uv, both deficits rise by (1-eps)g; Breaker claims g edges greedily by exp(lam D_u)+exp(lam D_v).
// Reports max deficit of a non-closed vertex at end of turns, vs ln(2n)/lam, and increases of Psi=Phi+(4 lam q/eps) m.
#include <bits/stdc++.h>
using namespace std; typedef double db; mt19937_64 R;
int n;vector<vector<char>>un;vector<int>dg;vector<db>D;db lam;
db P(int v){return dg[v]?exp(lam*D[v]):0;}
vector<int>ord;void srt(){ord.clear();for(int i=0;i<n;i++)if(dg[i])ord.push_back(i);sort(ord.begin(),ord.end(),[](int a,int b){return D[a]>D[b];});}
void fixup(int v){size_t i=find(ord.begin(),ord.end(),v)-ord.begin();if(!dg[v]){ord.erase(ord.begin()+i);return;}
 while(i+1<ord.size()&&D[ord[i+1]]>D[v]){swap(ord[i],ord[i+1]);i++;} while(i>0&&D[ord[i-1]]<D[v]){swap(ord[i],ord[i-1]);i--;}}
bool best(int&a,int&b,db&val){val=-1;for(size_t i=0;i+1<ord.size();i++){db pi=P(ord[i]);if(pi+P(ord[i+1])<=val)break;
  for(size_t j=i+1;j<ord.size();j++){db s=pi+P(ord[j]);if(s<=val)break;if(un[ord[i]][ord[j]]){val=s;a=ord[i];b=ord[j];break;}}}return val>=0;}
long E;void take(int a,int b){un[a][b]=un[b][a]=0;dg[a]--;dg[b]--;E--;}
int main(int c,char**v){n=atoi(v[1]);int q=atoi(v[2]);db eps=atof(v[3]);lam=atof(v[4]);int mk=atoi(v[5]);R.seed(atoi(v[6]));int gm=atoi(v[7]);
 un.assign(n,vector<char>(n,1));for(int i=0;i<n;i++)un[i][i]=0;dg.assign(n,n-1);D.assign(n,0);E=(long)n*(n-1)/2;
 bool hyp=32*lam*q<=eps*eps+1e-12;db maxD=0;int inc=0,turns=0;db worst=-1e18,psi0=n+4*lam*q/eps*2,maxPsi=0;
 vector<int>S;int ssz=max(4,n/8);vector<int>perm(n);iota(perm.begin(),perm.end(),0);size_t pp=0;vector<pair<int,int>>round_;
 srt();db prev=psi0;
 while(E>0){int u=-1,w=-1;db val;
  auto inS=[&](bool lowdeg){ // best unclaimed edge inside S
    db bs=-1;for(size_t i=0;i<S.size();i++)for(size_t j=0;j<i;j++)if(un[S[i]][S[j]]){db s=D[S[i]]+D[S[j]]+(lowdeg?-0.0:0)+1e-6*(R()%1000);if(lowdeg)s=-fabs(D[S[i]]-D[S[j]])+0.01*min(D[S[i]],D[S[j]]);if(s>bs||u<0){bs=s;u=S[i];w=S[j];}}};
  if(mk==0){best(u,w,val);}                                      // max-potential edge
  else if(mk==1){ if(S.empty()){for(int i=0;i<ssz&&i<(int)ord.size();i++)S.push_back(ord[i]);} // needy clique: top set, exhaust inside, restart with new top set
    inS(false); if(u<0){S.clear();for(int i=0;i<ssz&&i<(int)ord.size();i++)S.push_back(ord[i]);inS(false);} if(u<0)best(u,w,val);}
  else if(mk==2){ // box-game: level-raising matchings in a shrinking set of survivors, restart at size<4
    if(S.size()<4||pp>=S.size()/2){ if(S.size()<4){S.clear();vector<int>o=ord;if(turns%2)shuffle(o.begin(),o.end(),R);for(int i=0;i<4*ssz&&i<(int)o.size();i++)S.push_back(o[i]);}
      else {sort(S.begin(),S.end(),[](int a,int b){return D[a]>D[b];});S.resize(max<size_t>(2,S.size()*3/4));} pp=0;}
    inS(true);pp++; if(u<0){S.clear();best(u,w,val);}}
  else if(mk==3){ // rounds of perfect matchings on the whole vertex set
    while(u<0){ if(round_.empty()){shuffle(perm.begin(),perm.end(),R);vector<char>us(n,0);for(int a:perm)if(!us[a]&&dg[a])for(int b:perm)if(!us[b]&&un[a][b]){us[a]=us[b]=1;round_.push_back({a,b});break;}}
      auto[a,b]=round_.back();round_.pop_back();if(un[a][b]){u=a;w=b;}}}
  else if(mk==4){ // exhaust: top vertex; partner needy but sharing few unclaimed edges with the needy set
    int T=min<int>(ord.size(),3*ssz);db bs=-1e18;for(int i=0;i<min(T,6);i++){for(int j=0;j<T;j++)if(j!=i&&un[ord[i]][ord[j]]){int cnt=0;for(int k=0;k<T;k++)cnt+=un[ord[j]][ord[k]]+un[ord[i]][ord[k]];
       db s=D[ord[i]]+D[ord[j]]-0.3*q*cnt/(db)T; if(s>bs){bs=s;u=ord[i];w=ord[j];}}} if(u<0)best(u,w,val);}
  else if(mk==5){ // star: keep hitting one vertex until closed
    if(S.empty()||!dg[S[0]]){S={ord[0]};} u=S[0];db bs=-1;for(int j:ord)if(un[u][j]){db s=(R()%2)?D[j]:-D[j];if(w<0||s>bs){bs=s;w=j;}}}
  else { // random unclaimed edge among the top vertices
    int T=min<int>(ord.size(),ssz);for(int k=0;k<200&&u<0;k++){int a=ord[R()%T],b=ord[R()%T];if(un[a][b]){u=a;w=b;}}if(u<0)best(u,w,val);}
  db mprev;{int a,b;best(a,b,mprev);}
  int g=gm==0?q:gm==1?1+R()%q:(turns%2?q:max(1,q/8));
  take(u,w);D[u]+=(1-eps)*g;D[w]+=(1-eps)*g;srt();
  int k;for(k=0;k<g;k++){int a,b;db x;if(!best(a,b,x))break;take(a,b);D[a]-=1;D[b]-=1;fixup(a);fixup(b);}
  turns++;if(k<g)break; // greedy ran out: game over
  db phi=0,m=0;for(int i=0;i<n;i++){phi+=P(i);if(dg[i])maxD=max(maxD,D[i]);}int a,b;if(!best(a,b,m))m=0;
  db psi=phi+4*lam*q/eps*m;if(psi>prev*(1+1e-12)){inc++;} worst=max(worst,(psi-prev)/prev);maxPsi=max(maxPsi,psi/psi0);prev=psi;}
 printf("n=%d q=%d eps=%.2f lamq=%.4f hyp=%d mk=%d g=%d turns=%d maxD=%.1f bound=%.1f ratio=%.3f maxD/q=%.2f PsiInc=%d worstRel=%.2e maxPsi/Psi0=%.3f\n",n,q,eps,lam*q,hyp,mk,gm,turns,maxD,log(2.0*n)/lam,maxD*lam/log(2.0*n),maxD/q,inc,worst,maxPsi);}
