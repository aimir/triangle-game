// own replay of blind greedy rule in the group model. plan beta eta pw gam step ; exact exp for forced claims, long double accumulations avoided
#include <bits/stdc++.h>
using namespace std;typedef vector<double> v1;typedef vector<v1> M;
int main(int c,char**v){ifstream f(v[1]);double be=atof(v[2]),eta=atof(v[3]);double pw=atof(v[4]),gam=atof(v[5]),st=atof(v[6]);
 int K;f>>K;v1 m(K);for(auto&x:m)f>>x;struct P{int A,B;double q;};vector<P>pl;string a,b;double q;while(f>>a>>b>>q)pl.push_back({(int)stoul(a,0,16),(int)stoul(b,0,16),q});
 const double thr=1e-3;M D(K,v1(K)),H(K,v1(K,1.0)),W=D,S=D,L=D,V=D,F=D;double th=getenv("TH")?atof(getenv("TH")):0;double best=-9,bv=-9,ba=-9;long steps=0;int bp=-1;
 for(size_t t=0;t<pl.size();t++){double left=pl[t].q;while(left>1e-13*pl[t].q){
  // state quantities
  for(int i=0;i<K;i++)for(int j=0;j<K;j++){double w=0,s=0;for(int k=0;k<K;k++)w+=m[k]*H[i][k]*H[j][k],s+=m[k]*(D[i][k]*H[k][j]+H[i][k]*D[k][j]);W[i][j]=w;S[i][j]=s;}
  auto viol=[&](int i,int j){double s=min(S[i][j],1.);return W[i][j]-1+be*(s-s*s/2);};
  for(int i=0;i<K;i++)for(int j=0;j<K;j++){ba=max(ba,viol(i,j));if(H[i][j]>thr){if(S[i][j]>best)best=S[i][j],bp=t;if(S[i][j]>=.5)bv=max(bv,viol(i,j));}}
  vector<pair<int,int>>pr;for(int i=0;i<K;i++)for(int j=i;j<K;j++){bool p=((pl[t].A>>i&1)&&(pl[t].B>>j&1))||((pl[t].A>>j&1)&&(pl[t].B>>i&1));if(p&&H[i][j]>thr)pr.push_back({i,j});}
  if(pr.empty())break;
  double vm=-1e9;auto lv=[&](int i,int j){return viol(i,j)-th*eta*log(m[i]*m[j]);};for(int i=0;i<K;i++)for(int j=0;j<K;j++)vm=max(vm,lv(i,j));
  for(int i=0;i<K;i++)for(int j=0;j<K;j++)L[i][j]=exp((lv(i,j)-vm)/eta);
  double Vm=0;for(int u=0;u<K;u++)for(int j=0;j<K;j++){double x=gam*L[u][j];for(int d=0;d<K;d++)x+=m[d]*(L[u][d]*(H[j][d]+be*max(0.,1-S[u][d])*D[j][d])+L[j][d]*(H[u][d]+be*max(0.,1-S[j][d])*D[u][d]));V[u][j]=x;if(H[u][j]>thr)Vm=max(Vm,x);}
  double Z=0;for(int u=0;u<K;u++)for(int j=0;j<K;j++){V[u][j]=H[u][j]>1e-9?H[u][j]*pow(min(1.,V[u][j]/Vm),pw):0;Z+=.5*m[u]*m[j]*V[u][j];}
  double T=0;for(auto&x:pr)T+=be*max(0.,1-S[x.first][x.second])*m[x.first]*m[x.second]*(x.first==x.second?.5:1);
  // forced: playing a-b closes (a,k) for k in N(b), and (b,k) for k in N(a)
  for(auto&r:F)fill(r.begin(),r.end(),0.);
  auto add=[&](int a,int b){for(int k=0;k<K;k++){double r=be*m[b]*D[b][k];F[a][k]+=r;F[k][a]+=r;}};
  for(auto&x:pr){add(x.first,x.second);if(x.first!=x.second)add(x.second,x.first);}
  double r=1e-9;for(int i=0;i<K;i++)for(int j=0;j<K;j++)if(H[i][j]>2*thr)r=max(r,max(F[i][j],V[i][j]*T/Z/H[i][j]*.12));for(auto&x:pr)r=max(r,be*max(m[x.first],m[x.second]));
  double mm=0;for(auto&x:pr)mm=max(mm,max(m[x.first],m[x.second]));
  double dd=min(left,min(st/r,st*20*eta/(be*mm)));
  for(int i=0;i<K;i++)for(int j=0;j<K;j++)H[i][j]=max(0.,H[i][j]*exp(-F[i][j]*dd)-V[i][j]*T/Z*dd);
  for(int i=0;i<K;i++)for(int j=0;j<i;j++)H[i][j]=H[j][i]=.5*(H[i][j]+H[j][i]);
  for(auto&x:pr){D[x.first][x.second]+=dd;if(x.first!=x.second)D[x.second][x.first]+=dd;}
  left-=dd;steps++;}}
 printf("pw %g gam %g eta %g st %g: maxS-1 %+.5f (play %d) viol(S>=.5) %+.5f viol(all) %+.5f steps %ld star %+.5f\n",pw,gam,eta,st,best-1,bp,bv,ba,steps,-sqrt(1-2/be));}
