// Independent test of the strategy of link3.tex Section 2 (written by the second agent, not from check_rows.cpp).
// One-label rule of Prop. four (B=1, D=0) on a real board: steps 1,2,3,4,5,7,8 are carried out; the errors that the lemmas bound are measured.
// usage: full n beta maker seed step5(0/1)    maker: 0 random pair of large real thr, 1 star then star between, 2 waste threats at a victim x, 3 pair (u,v) with largest model S among samples
#include <bits/stdc++.h>
using namespace std;typedef double db;typedef vector<int> vi;
int main(int c,char**v){int n=atoi(v[1]);db beta=atof(v[2]);int mk=atoi(v[3]);mt19937 E(atoi(v[4]));int s5=atoi(v[5]);db q=sqrt(beta*n),tau=.05,kap=.05,eps0=tau/4;
 db cc=beta/2-.02;vector<vector<char>>st(n,vector<char>(n,0));// 0 open 1 Maker 2 Breaker
 vector<vi>N(n);vector<db>a(n,1);vector<vector<char>>com(n,vector<char>(n,0));vector<vector<int>>mk_(n);vector<vector<char>>ism(n,vector<char>(n,0));vi mcount(n,0);long used=0,mx=0;db maxM=0,maxD=0,maxS=0,maxEx=0;int turns=0,bad=0,over=0;
 for(int i=0;i<n;i++)st[i][i]=2;
 long cnt=0;auto claim=[&](int x,int y){if(x!=y&&st[x][y]==0){st[x][y]=st[y][x]=2;cnt++;return true;}return false;};
 auto Sm=[&](int u,int w){db s=0;for(int k:N[u])s+=a[k]*a[w];for(int k:N[w])s+=a[k]*a[u];return s/q;};
 auto thr=[&](int u,int w){int s=0;for(int k:N[u])s+=st[k][w]==0;for(int k:N[w])s+=st[k][u]==0;return s;};
 auto mark=[&](int x){for(int y=0;y<n;y++)if(st[x][y]==0&&!ism[x][y]&&a[x]*a[y]<tau){ism[x][y]=ism[y][x]=1;mk_[x].push_back(y);mk_[y].push_back(x);mcount[x]++;mcount[y]++;}};
 int vic=0,ph=0;vi hot={1,2,3,4,5,6};db Dx=0;int xs=-1;vector<db>P(n,0),C(n,0);db mxPC=-1e9,mnPC=1e9;long pt=0;
 for(int t=0;t<n*(int)q;t++){int u=-1,w=-1;
  if(mk==0||mk==3){db bs=-1;for(int k=0;k<60;k++){int i=E()%n,j=E()%n;if(E()%2)i=hot[E()%hot.size()];if(st[i][j])continue;db s=mk==0?thr(i,j):Sm(i,j);s+=1e-3*(E()%100);if(s>bs)bs=s,u=i,w=j;}}
  if(mk==1){int h=hot[t%hot.size()];vi op;for(int y=0;y<n;y++)if(st[h][y]==0)op.push_back(y);if(op.empty()){hot.erase(find(hot.begin(),hot.end(),h));if(hot.empty())break;continue;}u=h;db bs=-1;for(int k=0;k<20;k++){int y=op[E()%op.size()];db s=thr(h,y);if(s>bs)bs=s,w=y;}}
  if(mk==2){// give the victim's closed partners common neighbours with it: play centre h in N(victim) to y with victim-y closed
   if((int)N[vic].size()<(int)(q/8)){vi op;for(int y=1;y<n;y++)if(st[vic][y]==0)op.push_back(y);if(op.empty())break;u=vic;w=op[E()%op.size()];}
   else{for(int k=0;k<4000&&u<0;k++){int h=N[vic][E()%N[vic].size()],y=E()%n;if(st[h][y]==0&&st[vic][y]==2&&!com[vic][y])u=h,w=y;}}}
  if(u<0){if(++bad>3)break;continue;}
  turns++;cnt=0;db S=Sm(u,w);int th=thr(u,w);maxS=max(maxS,S);maxEx=max(maxEx,th/q-S);
  st[u][w]=st[w][u]=1;
  auto acc=[&](int k,int z){if(k==z)return;if(!com[k][z]){db Fz=a[k]*a[z];C[k]+=Fz;C[z]+=Fz;if(st[k][z]==0){P[k]++;P[z]++;pt++;}else if(0)puts("");}com[k][z]=com[z][k]=1;};
  for(int k:N[u])if(k!=w)acc(k,w);for(int k:N[w])if(k!=u)acc(k,u);
  if(t%20==0)for(int k=0;k<n;k++){mxPC=max(mxPC,P[k]-C[k]);mnPC=min(mnPC,P[k]-C[k]);}
  vi nu=N[u],nw=N[w];for(int k:nu)claim(k,w);for(int k:nw)claim(k,u);N[u].push_back(w);N[w].push_back(u);
  db f=max(0.,1-S)*q,su=cc*a[w]*q/beta,sw=cc*a[u]*q/beta;if(su+sw>f){over++;db z=f/(su+sw);su*=z;sw*=z;}
  for(int e=0;e<2;e++){int x=e?w:u;db s=e?sw:su;db W=0;for(int y=0;y<n;y++)if(y!=x&&!com[x][y])W+=a[x]*a[y];db Nn=W+tau*n;int k=ceil(s);vi op;for(int y=0;y<n;y++)if(st[x][y]==0)op.push_back(y);if((int)op.size()>Nn)mx++;
   for(int i=0;i<k&&!op.empty();i++){int j=E()%op.size();claim(x,op[j]);op[j]=op.back();op.pop_back();}a[x]*=exp(-s/Nn);mark(x);
   int m=ceil(kap*s);for(int y:mk_[x]){if(!m)break;if(claim(x,y))m--;}}
  for(int e=0;e<2;e++){int x=e?w:u;int m=ceil(kap*q);for(int y=0;y<n&&m;y++){int z=(y+t*7)%n;if(claim(x,z))m--;}}
  // row errors every 10 turns; step 5 at the worst row
  if(t%10==0||s5){db b=-1e9;static vi cand;if(t%10==0){for(int x=0;x<n;x+=(x<200?1:7)){db W=0;int o=0;for(int y=0;y<n;y++)if(y!=x){if(!com[x][y])W+=a[x]*a[y];o+=st[x][y]==0;}if(o-W>b)b=o-W,xs=x;}maxD=max(maxD,b/n);Dx=b;}
   if(s5&&Dx>eps0*n&&xs>=0){int m=ceil(max(0.,q*S-th))+ceil(kap*q);for(int y=0;y<n&&m;y++)if(claim(xs,(y+t)%n))m--;}}
  used=max(used,cnt);}
 int mm=*max_element(mcount.begin(),mcount.end());
 printf("account: max (P-C)/n %.4f, min %.4f, allowed tau %.3f, eps0 %.4f, paid threats per turn/q %.3f\n",mxPC/n,mnPC/n,tau,eps0,pt/(db)max(1,turns)/q);printf("n %d beta %.1f maker %d step5 %d: turns %d, model S max %.3f, real thr/q - S max %.3f, row error max %.4f n (limit 3eps0=%.4f), marked per vertex max %.4f n (limit 2tau=%.2f), invalid row claims %ld, claims per turn max %.3f q, budget cuts %d\n",n,beta,mk,s5,turns,maxS,maxEx,maxD,3*eps0,mm/(db)n,2*tau,mx,used/q,over);}
