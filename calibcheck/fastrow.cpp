// One fast row x on a frozen background: tests against the type cell only, or also against patterns O(k)&R of small samples R.
// Cell G with N vertices k. Set Y'=B u B'' (y's). Typical k: open to each y with prob h. Special k in A: open to all of B, to a share of B'' so that the total is typical.
// x plays only k in A (smallest G first or random). f=q-|N(x)&O(k)| free claims at x by the rule of calib.tex restricted to row x (Remark: single row functions).
// Output: number of plays x could make inside A, and |N(x)&O(y)|/q for y in B compared with the typical value h*b.
// usage: fastrow N beta h sizeA/q samples s c seed
#include <bits/stdc++.h>
using namespace std;
int main(int ac,char**av){int N=atoi(av[1]);double be=atof(av[2]),h=atof(av[3]),ra=atof(av[4]);int ns=atoi(av[5]),s=atoi(av[6]);double c=atof(av[7]);mt19937_64 g(atoi(av[8]));uniform_real_distribution<double>U(0,1);
  int q=(int)ceil(sqrt(be*N)),nA=ra*q,m=400; // m sampled y's, first h*m of them are B
  int nB=h*m;vector<vector<char>>O(N,vector<char>(m));double h2=max(0.,(h*m-nB)/(m-nB)); // special k: B fully open, B'' open with prob h2 (=0)
  for(int k=0;k<N;k++)for(int y=0;y<m;y++)O[k][y]=k<nA?(y<nB?1:U(g)<h2):U(g)<h;
  // functions: samples R_i (s random y's), F_i(k)=1[k open to all of R_i]; plus the cell function 1. weights equal
  vector<vector<int>>mem(ns);vector<vector<int>>of(N);
  for(int i=0;i<ns;i++){vector<int>R;while((int)R.size()<s){int y=g()%m;if(find(R.begin(),R.end(),y)==R.end())R.push_back(y);}for(int k=0;k<N;k++){bool ok=1;for(int y:R)ok&=O[k][y];if(ok){mem[i].push_back(k);of[k].push_back(i);}}}
  vector<double>Z(ns,0),A(ns,0),D(ns);double ka=c/q,ga=23*c,w=1./(2*ns+2);vector<char>op(N,1);vector<double>G(N);vector<int>Nx;long openA=nA;
  while(1){for(int i=0;i<ns;i++)D[i]=ka*w*(exp(ka*Z[i]-ga*ka*A[i])-exp(-ka*Z[i]-ga*ka*A[i]));
    for(int k=0;k<N;k++){double x=0;for(int i:of[k])x+=D[i];G[k]=x+1e-13*U(g);}
    int e=-1;for(int t=0;t<nA;t++)if(op[t]&&(e<0||G[t]>G[e]))e=t; // Maker takes the special k that Breaker likes least
    if(e<0)break;int thr=0;{double r=0;for(int k:Nx){int cnt=0;for(int y=0;y<40;y++)cnt+=0;r+=h;}thr=r;} // |N(x)&O(k)| typical = h*deg
    int f=q-thr;if(f<=0)break;op[e]=0;Nx.push_back(e);for(int i:of[e])Z[i]-=f,A[i]+=f;
    vector<int>v;for(int k=0;k<N;k++)if(op[k])v.push_back(k);if((int)v.size()<=f)break;nth_element(v.begin(),v.begin()+f,v.end(),[&](int a,int b){return G[a]<G[b];});
    for(int j=0;j<f;j++){op[v[j]]=0;for(int i:of[v[j]])Z[i]+=1,A[i]+=1;}}
  double b=Nx.size()/(double)q,ov=0,ov2=0;for(int y=0;y<m;y++){int r=0;for(int k:Nx)r+=O[k][y];(y<nB?ov:ov2)+=r;}
  printf("N %d q %d h %.2f |A| %d samples %d of size %d c %.3f: plays inside A %zu (level b=%.3f, star value %.3f); |N(x)&O(y)|/q: B %.3f, B'' %.3f, typical %.3f\n",N,q,h,nA,ns,s,c,Nx.size(),b,1-sqrt(1-2/be),ov/nB/q,ov2/(m-nB)/q,h*b);
}
