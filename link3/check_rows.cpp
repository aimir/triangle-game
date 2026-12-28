// Real board, one-label rule of Proposition "four" with its survival numbers F=a_x a_y (model numbers, not re-estimated).
// Maker attacks single vertices x (the "victims"): he raises x to level .25 on random leaves Y=N(x), then joins the y in Y
// to vertices z that are ALREADY CLOSED to x. The model books the threat xz (weight F_xz), but it is not real, so
// D_x = |U_x| - sum_{no common nbr} F_xy grows. Step 5 of the strategy pays for it: (qS-th)^+ + kappa q claims at the worst row.
// usage: check_rows n beta victims comp(0/1) seed
#include <bits/stdc++.h>
using namespace std; typedef vector<char> vc;
int main(int c,char**v){int n=atoi(v[1]);double beta=atof(v[2]);int V=atoi(v[3]),comp=atoi(v[4]);mt19937_64 g(atoi(v[5]));
 double q=sqrt(beta*n),cc=beta/2-.1,tau=.02,ka=.03;vector<vc> st(n,vc(n,0)),cn(n,vc(n,0));vector<vector<int>> N(n);vector<double> a(n,1.);
 auto claim=[&](int x,int y){if(x!=y&&!st[x][y]){st[x][y]=st[y][x]=2;return true;}return false;};
 auto thr=[&](int u,int w){int t=0;for(int x:N[u])t+=!st[x][w];for(int x:N[w])t+=!st[x][u];return t;};
 auto Sq=[&](int u,int w){double s=0;for(int x:N[u])s+=a[x]*a[w];for(int x:N[w])s+=a[x]*a[u];return s;};
 auto D=[&](int x){double s=0;for(int y=0;y<n;y++)if(y!=x)s+=(st[x][y]==0)-(cn[x][y]?0.:a[x]*a[y]);return s;};
 double maxratio=0,excess=0;long turns=0,viol=0;vector<int> vic;for(int i=0;i<V;i++)vic.push_back(i);
 auto play=[&](int u,int w){turns++;int th=thr(u,w);double S=Sq(u,w);maxratio=max(maxratio,th/q);
  st[u][w]=st[w][u]=1;for(int x:N[u]){cn[x][w]=cn[w][x]=1;claim(x,w);}for(int x:N[w]){cn[x][u]=cn[u][x]=1;claim(x,u);}
  N[u].push_back(w);N[w].push_back(u);excess+=max(0.,S-th);
  double su=cc*a[w]*q/beta,sw=cc*a[u]*q/beta;
  for(auto pr:{make_pair(u,su),make_pair(w,sw)}){int x=pr.first;double s=pr.second;vector<int> U;double W=0;
   for(int y=0;y<n;y++)if(y!=x){if(!st[x][y])U.push_back(y);if(!cn[x][y])W+=a[x]*a[y];}
   double NN=W+tau*n;if(U.size()>NN)viol++;int k=ceil(s);
   for(int i=0;i<k&&!U.empty();i++){int r=g()%U.size();claim(x,U[r]);U[r]=U.back();U.pop_back();}a[x]*=exp(-s/NN);}
  if(comp){int b=-1;double bd=5;for(int x:vic){double d=D(x);if(d>bd){bd=d;b=x;}}
   if(b>=0){int k=ceil(max(0.,S-th)+ka*q);vector<int> U;for(int y=V;y<n;y++)if(!st[b][y])U.push_back(y);
    for(int i=0;i<k&&!U.empty();i++){int r=g()%U.size();claim(b,U[r]);U[r]=U.back();U.pop_back();}}}
 };
 int L=.25*q;for(int x:vic)for(int i=0;i<L;i++){int y;int tr=0;do{y=V+g()%(n-V);}while((st[x][y]||N[y].size()>0)&&++tr<100000);play(x,y);}
 double D0=-1e9;for(int x:vic)D0=max(D0,D(x));
 vector<int> z(n);iota(z.begin(),z.end(),0);
 for(int x:vic){for(int y:vector<int>(N[x])){shuffle(z.begin(),z.end(),g);for(int w:z){if(N[y].size()>=.6*q)break;
   if(w>=V&&w!=y&&st[x][w]==2&&!cn[x][w]&&!st[y][w]&&N[w].size()<8)play(y,w);}}}
 double Dm=-1e9,open=0;for(int x:vic){double d=D(x);Dm=max(Dm,d);int o=0;for(int y=0;y<n;y++)o+=!st[x][y];open=max(open,(double)o);}
 printf("n %d beta %.1f victims %d compensation %d: turns %ld, largest D_x/n before %.4f, after %.4f, open pairs of a victim/n %.3f, unreal threats per turn/q %.3f, row bound violated at %ld claims, largest th/q %.2f\n",n,beta,V,comp,turns,D0/n,Dm/n,open/n,excess/turns/q,viol,maxratio);}
