// Attack a) on a real board: Maker keeps passive forced claims away from a set X1 of rows.
// Phase 1: every x in X1 plays b*q random partners k in K = V \ X1 (claims at x: threats, then random). Phase 2: k in K plays z with the smallest
// J(k,z) = |N(k)&X1&O(z)| among open pairs, d*q plays per k. Breaker: all threats, then free claims at the pair played: rule 0 random (k,z'), (k',z);
// rule 1 the k-half goes to the z' with the smallest J(k,z') (the test F(k,z)=J(k,z) of step 4 of the plan, one row at a time).
// Output: passive claims at X1 divided by the number expected for typical pairs, sum |N(k)&X1| |O(x)|/n.
// usage: passive n beta L b d rule seed     |X1| = L*q
#include <bits/stdc++.h>
using namespace std;
int main(int ac,char**av){int n=atoi(av[1]);double be=atof(av[2]),L=atof(av[3]),b=atof(av[4]),d=atof(av[5]);int rule=atoi(av[6]);mt19937 g(atoi(av[7]));
  int q=ceil(sqrt(be*n)),r=max(1.,L*q);vector<vector<char>>op(n,vector<char>(n,1));vector<vector<int>>N(n);vector<int>nx1(n,0);vector<int>open(n,n-1);for(int i=0;i<n;i++)op[i][i]=0;
  auto close=[&](int a,int c){if(op[a][c]){op[a][c]=op[c][a]=0;open[a]--;open[c]--;return 1;}return 0;};
  auto turn=[&](int x,int y,bool ph2){close(x,y);int f=q;for(int k:N[x])f-=close(k,y);for(int k:N[y])f-=close(k,x);N[x].push_back(y);N[y].push_back(x);if(f<0)f=0;return f;};
  for(int j=0;j<(int)(b*q);j++)for(int x=0;x<r;x++){int y,t=0;do y=r+g()%(n-r);while(!op[x][y]&&++t<100000);if(!op[x][y])continue;int f=turn(x,y,0);
    int c=0;for(int t2=0;t2<50*n&&c<f&&open[x]>0;t2++)c+=close(x,g()%n);}
  double act=0,typ=0;long plays=0,passive=0;vector<int>J(n);vector<pair<int,int>>v;double hs=0;for(int x=0;x<r;x++)hs+=open[x];double h0=hs/r/n;
  int per=d*q;vector<int>ks;for(int i=0;i<per;i++)for(int k=r;k<n;k++)ks.push_back(k);
  for(int k:ks){vector<int>T;for(int x:N[k])if(x<r)T.push_back(x);if(T.empty()||open[k]<=0)continue;fill(J.begin(),J.end(),0);for(int x:T)for(int z=r;z<n;z++)J[z]+=op[x][z];
    int z=-1,cnt=0;for(int y=r;y<n;y++)if(op[k][y]){if(z<0||J[y]<J[z])z=y,cnt=1;else if(J[y]==J[z]&&g()%++cnt==0)z=y;}if(z<0)continue;
    for(int x:T)typ+=open[x]/(double)n;act+=J[z];plays++;
    if(rule==1){v.clear();for(int y=r;y<n;y++)if(op[k][y]&&y!=z)v.push_back({J[y]*1000+(int)(g()%1000),y});}
    int f=turn(k,z,1);int c=0,h=f/2;
    if(rule==1){int m=min(h,(int)v.size());if(m)nth_element(v.begin(),v.begin()+m-1,v.end());for(int i=0;i<m;i++)c+=close(k,v[i].second);}
    for(int t=0;t<20*n&&c<h&&open[k]>0;t++)c+=close(k,g()%n);for(int t=0;t<20*n&&c<f&&open[z]>0;t++)c+=close(z,r+g()%(n-r));}
  double t=0;for(int k=r;k<n;k++)for(int x:N[k])t+=x<r;
  printf("n %d q %d |X1| %d (%.1f q) mean |N(k)&X1| %.2f h(X1) after phase 1 %.2f rule %d: plays %ld, passive claims per row/n %.3f, ratio to typical %.3f\n",n,q,r,L,t/(n-r),h0,rule,plays,act/r/n,act/typ);
}
