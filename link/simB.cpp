// Real game on K_n, Breaker = strategy of Theorem B (heuristic parameters: omega chosen by hand, far below the size the theorem needs). A = first a vertices. Makers: several.
#include <bits/stdc++.h>
using namespace std;mt19937 G;int n,q,na;vector<vector<char>>st;vector<vector<int>>N;vector<int>b,oA; // st 0 open 1 maker 2 breaker
int main(int c,char**v){n=atoi(v[1]);double be=atof(v[2]);na=atof(v[3])*n;int mode=atoi(v[4]);G.seed(atoi(v[5]));double om=atof(v[6]);q=ceil(sqrt(be*n));st.assign(n,vector<char>(n,0));N.assign(n,{});
 vector<double>D1(n,0),D2(n,0),c1(n,0),c2(n,0);auto isA=[&](int x){return x<na;};int maxthr=0,maxd=0,turns=0;long over=0;
 auto cl=[&](int x,int y){if(st[x][y])return false;st[x][y]=st[y][x]=2;for(int k=0;k<2;k++){if(isA(x))c1[x]++;if(isA(y))c2[x]++;swap(x,y);}return true;};
 auto opA=[&](int x){for(int y=0;y<na;y++)if(y!=x&&!st[x][y])return y;return -1;};auto thr=[&](int x,int y){int t=0;for(int w:N[x])t+=!st[w][y]&&w!=y;for(int w:N[y])t+=!st[w][x]&&w!=x;return t;};
 int cur=0;for(;;turns++){int bu=-1,bv=-1,bt=-1;auto tryp=[&](int x,int y){if(x==y||st[x][y])return;int t=thr(x,y);if(t>bt)bt=t,bu=x,bv=y;};
  if(mode==0){for(;cur<na&&bu<0;){for(int k=0;k<60;k++)tryp(cur,G()%n);if(bu<0){for(int y=0;y<n;y++)tryp(cur,y);if(bu<0)cur++;}}}           // stars one after the other
  else if(mode==1){for(int k=0;k<300;k++)tryp(G()%na,G()%n);if(bu<0)for(int x=0;x<na;x++)for(int y=0;y<n;y++)tryp(x,y);}               // greedy on threats
  else{for(int k=0;k<400&&bu<0;k++){int x=(turns/2)%na;tryp(x,(turns%2||na==n)?G()%na:na+G()%(n-na));if(bu<0)tryp(G()%na,G()%n);}if(bu<0)for(int x=0;x<na;x++)for(int y=0;y<n;y++)tryp(x,y);} // all of A evenly, alternating inside and outside
  if(bu<0)break;int u=bu,w=bv;if(!isA(u))swap(u,w);maxthr=max(maxthr,bt);if(bt>q){printf("MAKER exceeds q: thr %d q %d turn %d deg %zu %zu\n",bt,q,turns,N[u].size(),N[w].size());return 0;}
  int a2=opA(u);bool half=!isA(w)&&a2>=0;vector<pair<int,int>>T;for(int x:N[u])if(!st[x][w])T.push_back({x,w});for(int x:N[w])if(!st[x][u])T.push_back({x,u});st[u][w]=st[w][u]=1;N[u].push_back(w);N[w].push_back(u);maxd=max({maxd,(int)N[u].size(),isA(w)?(int)N[w].size():0});
  int g=q;for(auto&e:T)if(cl(e.first,e.second)){g--;int x=e.first,y=e.second;for(int k=0;k<2;k++){if(isA(x))D1[x]++;if(isA(y))D2[x]++;swap(x,y);}}
  auto add=[&](int x,int y,double z){for(int k=0;k<2;k++){if(isA(x))D1[x]+=z;if(isA(y))D2[x]+=z;swap(x,y);}};if(half){add(u,w,.5*g);add(u,a2,.5*g);}else add(u,w,g);
  // greedy: value of a pair xy = p1x+p1y + (y in A)p2x + (x in A)p2y ; vertices sorted, best partner by scan over the best few
  auto p1=[&](int x){return isA(x)?exp(om*(D1[x]-c1[x])):0.;};auto p2=[&](int x){return exp(om*(D2[x]-c2[x]));};
  vector<double>P1(n),P2(n);for(int x=0;x<n;x++)P1[x]=p1(x),P2[x]=p2(x);
  for(;g>0;g--){double best=-1;int x0=-1,y0=-1;static vector<int>o;if(o.empty()){o.resize(n);iota(o.begin(),o.end(),0);}vector<int>top(o);partial_sort(top.begin(),top.begin()+8,top.end(),[&](int i,int j){return P1[i]+P2[i]>P1[j]+P2[j];});
   for(int i=0;i<8;i++){int x=top[i];for(int y=0;y<n;y++)if(y!=x&&!st[x][y]){double z=P1[x]+P1[y]+(isA(y)?P2[x]:0)+(isA(x)?P2[y]:0);if(z>best)best=z,x0=x,y0=y;}}
   if(x0<0)break;cl(x0,y0);P1[x0]=p1(x0);P1[y0]=p1(y0);P2[x0]=p2(x0);P2[y0]=p2(y0);}}
 printf("n %d q %d |A| %d mode %d: no win, turns %d, max threats/q %.3f, max degree in A/q %.3f\n",n,q,na,mode,turns,maxthr/(double)q,maxd/(double)q);}
