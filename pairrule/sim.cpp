// Independent simulator of the pair rule (long double, midpoint steps). H = exp(-beta D^2)*F.
// plan: K, masses, then lines "maskA maskB amount" (hex masks), amount = increase of D (density) on the pairs, all pairs together; stops when pairs are used up.
#include <bits/stdc++.h>
using namespace std;typedef long double L;
int K;vector<L>m;L be;typedef vector<vector<L>> M;
struct St{M D,F;};
M Hof(const St&s){M H(K,vector<L>(K));for(int i=0;i<K;i++)for(int j=i;j<K;j++){L t=0;for(int k=0;k<K;k++)t+=m[k]*s.D[i][k]*s.D[k][j];H[i][j]=H[j][i]=expl(-be*t)*max((L)0,s.F[i][j]);}return H;}
L Sof(const St&s,const M&H,int a,int b){L t=0;for(int k=0;k<K;k++)t+=m[k]*(s.D[a][k]*H[k][b]+s.D[b][k]*H[k][a]);return t;}
int main(int c,char**v){be=strtold(v[1],0);ifstream f(v[2]);vector<L> hs;for(int i=3;i<c;i++)hs.push_back(strtold(v[i],0));if(hs.empty())hs={.01,.0025,.0005};
 f>>K;m.resize(K);for(auto&x:m)f>>x;vector<tuple<int,int,L>>P;string a,b;L q;while(f>>a>>b>>q)P.push_back({(int)stoul(a,0,16),(int)stoul(b,0,16),q});
 for(L h:hs){St s;s.D=M(K,vector<L>(K,0));s.F=M(K,vector<L>(K,1));L worst=-9;bool last=(h==hs.back());L bestS=0;
  for(auto&[A,B,amt]:P){L left=amt;L mA=0,mB=0;for(int i=0;i<K;i++){if(A>>i&1)mA+=m[i];if(B>>i&1)mB+=m[i];}
   vector<pair<int,int>>pr;for(int i=0;i<K;i++)for(int j=i;j<K;j++)if(((A>>i&1)&&(B>>j&1))||((A>>j&1)&&(B>>i&1)))pr.push_back({i,j});
   while(left>1e-15L){ // step: also resolve the closing of F
    auto H=Hof(s);vector<L>r(pr.size());L dd=min(left,h);bool any=false;
    auto rate=[&](const St&s,const M&H,int i,int j){L S=Sof(s,H,i,j);if(S>bestS)bestS=S;L e=0;for(int k=0;k<K;k++)e+=m[k]*s.D[i][k]*s.D[k][j];return be*max((L)0,1-S)*expl(be*e);};
    for(size_t t=0;t<pr.size();t++){auto[i,j]=pr[t];if(s.F[i][j]>1e-9L){any=true;r[t]=rate(s,H,i,j);}else r[t]=-1;}
    if(!any)break;for(size_t t=0;t<pr.size();t++)if(r[t]>0){auto[i,j]=pr[t];dd=min(dd,max((L)1e-7,min(h/ r[t], s.F[i][j]/r[t])));}
    St w=s;for(size_t t=0;t<pr.size();t++)if(r[t]>=0){auto[i,j]=pr[t];w.D[i][j]+=dd/2;if(i!=j)w.D[j][i]+=dd/2;w.F[i][j]=max((L)0,w.F[i][j]-r[t]*dd/2);w.F[j][i]=w.F[i][j];}
    auto H2=Hof(w);for(size_t t=0;t<pr.size();t++)if(r[t]>=0){auto[i,j]=pr[t];L r2=rate(w,H2,i,j);s.D[i][j]+=dd;if(i!=j)s.D[j][i]+=dd;s.F[i][j]=max((L)0,s.F[i][j]-r2*dd);s.F[j][i]=s.F[i][j];}
    left-=dd;}
   auto H=Hof(s);L big=-9;int bi=0,bj=0;L bS=0,bW=0;for(int i=0;i<K;i++)for(int j=i;j<K;j++){L S=Sof(s,H,i,j),W=0;for(int k=0;k<K;k++)W+=m[k]*H[i][k]*H[j][k];L x=W-1+be*(S-S*S/2);if(S>1)x=W-1+be/2;if(x>big)big=x,bi=i,bj=j,bS=S,bW=W;}
   worst=max(worst,big);if(last){printf("%x x %x: viol %.4Le at %d%d S %.6Lf W %.6Lf H %.3Lf | x",A,B,big,bi,bj,bS,bW,H[bi][bj]);for(int i=0;i<K;i++){L x=0;for(int k=0;k<K;k++)x+=m[k]*s.D[i][k];printf(" %.4Lf",x);}puts("");}}
  printf("h %.4Lf largest violation %.6Le, largest S while playing %.6Lf, 1-zeta %.6Lf\n",h,worst,bestS,1-sqrtl(1-2/be));}
}
