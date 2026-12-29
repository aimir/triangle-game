// The star lemma in the form used in counting.tex (no v_0): a real star game with large A_0, p, A_1. Own program.
// Vertices: x, its d old neighbours N, the other p-1-d vertices of P, and R0 = V\P. Breaker's old claims: A_0 pairs inside R0 (several shapes),
// A_1 pairs between R0 and N, and c(x) claims at x (all to R0, the worst place). n is the smallest value that (cond) allows, with
// Gamma = g0 + g1 sqrt(A_0) + g2 A_1^(2/3) (text: 4000, 60, 16). Maker: y with waste and degree <= 3 times the average (random such y, or the worst).
// After every turn: X_j >= Gamma+G_j-W_j, W_j <= (Gamma+G_j)/2, F_j <= A_0+G_j, D_j <= A_1+G_j+sum f_i, L_j > 0. End: a threat stays open.
// usage: star_check q d zlead A0/q^2 A1/q p/q shape breaker choice seed [g0 g1 g2]
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef unsigned long long ull;
int main(int ac,char**av){ ll q=atoll(av[1]);int d0=atoi(av[2]);double z=atof(av[3]);ll A0=atof(av[4])*q*q,A1=atof(av[5])*q,p=atof(av[6])*q+1+d0;int sh=atoi(av[7]),br=atoi(av[8]),chs=atoi(av[9]);mt19937_64 R(atoi(av[10]));
  double g0=4000,g1=60,g2=16;if(ac>13){g0=atof(av[11]);g1=atof(av[12]);g2=atof(av[13]);}
  ll cx=max<ll>(0,(ll)ceil((d0-z)*q)); double Psi=(double)q*d0-cx-d0*(double)d0/2, Gam=g0+g1*sqrt((double)A0)+g2*pow((double)A1,2.0/3); ll n=ceil((q*(double)q+3*q)/2+2-Psi+p+Gam);
  int r=n-p; if(cx>=r){puts("c(x) too large");return 1;} int V=r+d0; int wd=(V+63)/64; vector<ull> M((size_t)V*wd,0); // vertices 0..r-1 = R0, r..r+d0-1 = N
  auto has=[&](int a,int b){return M[(size_t)a*wd+(b>>6)]>>(b&63)&1;}; auto put=[&](int a,int b){M[(size_t)a*wd+(b>>6)]|=1ull<<(b&63);M[(size_t)b*wd+(a>>6)]|=1ull<<(a&63);};
  vector<char> inR(V,0); vector<int> perm(r);iota(perm.begin(),perm.end(),0);shuffle(perm.begin(),perm.end(),R); vector<int> Rl; for(int i=0;i<r;i++){int y=perm[i]; if(i>=cx){inR[y]=1;Rl.push_back(y);}}
  vector<int> deg(V,0),was(V,0); // degree inside R, waste
  ll a0=0; auto add0=[&](int a,int b){ if(a!=b&&!has(a,b)){put(a,b);deg[a]++;deg[b]++;a0++;return true;}return false;}; vector<char> Z(V,0);
  if(sh==0){int k=0;while((ll)k*(k+1)/2<=A0&&k<(int)Rl.size())k++;k--;for(int i=0;i<k;i++)Z[Rl[i]]=1; for(int i=0;i<k&&a0<A0;i++)for(int j=0;j<i&&a0<A0;j++)add0(Rl[i],Rl[j]);}   // one clique Z
  if(sh==1)while(a0<A0)add0(Rl[R()%Rl.size()],Rl[R()%Rl.size()]);                                                       // random graph
  if(sh==2){int k=sqrt((double)A0)+1;for(int i=0;i<k&&a0<A0;i++)for(int j=0;j<k&&a0<A0;j++)add0(Rl[i],Rl[(k+j)%Rl.size()]);}  // complete bipartite
  if(sh==3){int k=2*A0/Rl.size()/2+1;for(int i=0;i<k&&a0<A0;i++)for(size_t j=0;j<Rl.size()&&a0<A0;j++)add0(Rl[i],Rl[j]);}     // few vertices closed to all
  if(sh==4){int s=max<int>(2,2*A0/(ll)Rl.size()+1);for(size_t b=0;b<Rl.size()&&a0<A0;b+=s)for(int i=0;i<s&&b+i<Rl.size();i++)for(int j=0;j<i&&a0<A0;j++)add0(Rl[b+i],Rl[b+j]);} // disjoint cliques, whole R
  if(sh==5){size_t s=max<int>(2,2*A0/(ll)Rl.size()+1),h=Rl.size()/2;s*=2;for(size_t b=0;b<h&&a0<A0;b+=s)for(size_t i=0;i<s&&b+i<h;i++)for(size_t j=0;j<i&&a0<A0;j++)add0(Rl[b+i],Rl[b+j]);} // cliques in one half
  ll a1=0;for(ll t=0;d0>0&&a1<A1&&t<50*A1+50;t++){int y=Rl[(br&1)?R()%Rl.size():(R()%max<size_t>(1,min<size_t>(Rl.size(),2*A1/d0+1)))],v=r+R()%d0;if(!has(y,v)){put(y,v);was[y]++;a1++;}}
  vector<int> N;for(int i=0;i<d0;i++)N.push_back(r+i); ll L=Rl.size(),d=d0; double X1=L-(q+1-d)*(q+2-d)/2.0; map<string,ll> F; ll chk=0; auto ck=[&](const char*s,bool ok){chk++;if(!ok)F[s]++;};
  ck("X_1>=Gamma",X1>=Gam-1e-6); double Gs=0,Ws=0,sf=0,minL=1e18,maxW=0,tight=1e18; bool win=false;ll turn=0;
  while(L>0){ turn++; ll u=q+1-d; double sw=0,sd=0; for(int y:Rl)if(inR[y]){sw+=was[y];sd+=deg[y];} double X=L-u*(u+1)/2.0;
    ck("X_j>=Gamma+G-W",X>=Gam+Gs-Ws-1e-6); ck("W_j<=(Gamma+G_j)/2",Ws<=(Gam+Gs)/2+1e-6); ck("F_j<=A_0+G_j",sd/2<=A0+Gs); ck("D_j<=A_1+G_j+sum f",sw<=A1+Gs+sf); maxW=max(maxW,Ws/(Gam+Gs)); tight=min(tight,(double)L);
    vector<int> c; for(int y:Rl)if(inR[y]&&was[y]<=3*sw/L&&deg[y]<=3*sd/L)c.push_back(y); ck("allowed y: more than a third",3*c.size()>(size_t)L); if(c.empty())break;
    int y=c[R()%c.size()]; if(chs==1)for(int v:c)if(was[v]>was[y]||(was[v]==was[y]&&deg[v]>deg[y]))y=v; // worst allowed y
    ll w=was[y],f=deg[y]; Ws+=w;sf+=f; inR[y]=0;L--; for(int t:Rl)if(inR[t]&&has(y,t)){deg[t]--;was[t]++;}   // y goes from R to N: old pairs y-t become waste
    ll thr=d-w; if(thr>q){win=true;break;} ll left=q-thr; for(int v:N)if(!has(y,v))put(y,v); N.push_back(y);d++;
    // free claims: g outside x, the rest at x
    ll g=0; auto claimRN=[&](int t,int v){ if(left>0&&inR[t]&&!has(t,v)){put(t,v);was[t]++;left--;g++;return true;}return false;}; auto claimRR=[&](int a,int b){ if(left>0&&a!=b&&inR[a]&&inR[b]&&!has(a,b)){put(a,b);deg[a]++;deg[b]++;left--;g++;return true;}return false;};
    if(Rl.size()>(size_t)2*L+50){vector<int> q2;for(int t:Rl)if(inR[t])q2.push_back(t);Rl.swap(q2);}
    ll share= br<=1?0: br==2?left/10: br==3?left/2: br==4?(u>q/2?left:0): br==5?(u<q/3?left/3:0): 0;
    for(ll k=0;k<20*share&&g<share&&L>0&&!Rl.empty();k++){ int t=Rl[R()%Rl.size()]; if(k&1)claimRN(t,N[R()%N.size()]);else claimRR(t,Rl[R()%Rl.size()]); }
    Gs+=g; // claims at x: which y does he close? 0,2.. those with the smallest waste+degree (keeps the bad ones for Maker), not in Z first; 1: random
    if(left>0&&L>0){ vector<int> cand;for(int t:Rl)if(inR[t])cand.push_back(t); auto cost=[&](int t){return (long)was[t]*4+deg[t];}; if((ll)cand.size()>left){ if(br!=1)nth_element(cand.begin(),cand.begin()+left,cand.end(),[&](int a,int b){return cost(a)<cost(b);}); else shuffle(cand.begin(),cand.end(),R); cand.resize(left);} 
      for(int t:cand){inR[t]=0;L--;left--;for(int s=0;s<0;s++);} vector<ull> gone(wd,0);for(int t:cand)gone[t>>6]|=1ull<<(t&63); for(int t:Rl)if(inR[t]){int k=0;for(int b=0;b<wd;b++)k+=__builtin_popcountll(M[(size_t)t*wd+b]&gone[b]);deg[t]-=k;} }
  }
  ck("Maker wins",win); printf("q=%lld d=%d z=%.1f A0=%lld A1=%lld p=%lld n=%lld (Gamma=%g,%g,%g -> %.0f) shape %d breaker %d choice %d | %s after %lld turns, degree %lld, min L %.0f, waste %.0f, max W/(Gamma+G) %.3f, free claims G %.0f | checks %lld FAILS %zu",q,d0,z,a0,a1,p,n,g0,g1,g2,Gam,sh,br,chs,win?"MAKER WINS":"Maker has no move",turn,d,tight,Ws,maxW,Gs,chk,F.size()); for(auto&k:F)printf(" [%s %lld]",k.first.c_str(),k.second); puts(""); }
