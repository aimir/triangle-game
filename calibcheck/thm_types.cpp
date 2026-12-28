// Theorem main of calib/calib.tex for the family of ALL pairs of unions of types (T types, all X,Y subsets of the types), large n.
// The board is only a table of numbers of open pairs per pair of types (pairs inside a type allowed). All functions summed explicitly.
// Remark (3) can be tested with classes=2: class = parity of the block of the turn, separate potentials.
// usage: thm_types n q T c maker fmode seed classes
// maker 0: smallest G inside target cell set {0}x{1}, then smallest G; 1 smallest G; 2 random; 3 moving target: cell of largest due/size ratio
#include <bits/stdc++.h>
using namespace std;
int main(int ac,char**av){
  double n=atof(av[1]);int q=atoi(av[2]),T=atoi(av[3]);double c=atof(av[4]);int mk=atoi(av[5]),fm=atoi(av[6]);mt19937_64 g(atoi(av[7]));int C=atoi(av[8]);
  int P=T*T;vector<double>sz(T);double s=0;for(int i=0;i<T;i++)s+=sz[i]=(i<2?.3:1.);for(auto&x:sz)x=floor(x/s*n);
  vector<long>op(P,0);auto id=[&](int a,int b){return a<b?a*T+b:b*T+a;};
  for(int a=0;a<T;a++)for(int b=a;b<T;b++)op[a*T+b]=a==b?(long)(sz[a]*(sz[a]-1)/2):(long)(sz[a]*sz[b]);
  int S=(1<<T)-1;struct Fn{int X,Y;};vector<Fn>fs;for(int X=1;X<=S;X++)for(int Y=X;Y<=S;Y++)fs.push_back({X,Y});
  int N=fs.size();double w=1./(2*N),ka=c/q,ga=23*c;
  vector<vector<float>>Fv(P);vector<int>cells;for(int a=0;a<T;a++)for(int b=a;b<T;b++){cells.push_back(a*T+b);Fv[a*T+b].resize(N);for(int k=0;k<N;k++)Fv[a*T+b][k]=((fs[k].X>>a)&1)*((fs[k].Y>>b)&1)+((fs[k].X>>b)&1)*((fs[k].Y>>a)&1);}
  vector<vector<double>>Z(C,vector<double>(N,0)),A=Z;vector<double>due(P,0);
  double inv=-1e9,mph=0;long t=0;vector<double>G(P);vector<float>d(N);
  while(1){int cl=C==1?0:(t/97)%C;double Phi=0;auto&z=Z[cl];auto&a=A[cl];
    #pragma GCC ivdep
    for(int k=0;k<N;k++){double lp=w*exp(ka*z[k]-ga*ka*a[k]),lm=w*exp(-ka*z[k]-ga*ka*a[k]);Phi+=lp+lm;d[k]=ka*(lp-lm);}
    double mn=1e18;for(int e:cells){double s=0;const float*f=Fv[e].data();for(int k=0;k<N;k++)s+=f[k]*d[k];G[e]=s;if(op[e]>0)mn=min(mn,s);}
    mph=max(mph,Phi);inv=max(inv,Phi-1-q*mn);
    int e=-1;if((mk==0||mk==3)&&op[1]>0)e=1;
    if(mk==3){double b=-1;for(int x:cells)if(op[x]>0){double r=due[x]/(op[x]+1.);if(r>b)b=r,e=x;}}
    if(mk==2)do e=cells[g()%cells.size()];while(!op[e]);
    if(e<0){double b=1e18;for(int x:cells)if(op[x]>0&&G[x]<b)b=G[x],e=x;}
    op[e]--;int f=fm==0?q:g()%(q+1);long tot=0;for(int x:cells)tot+=op[x];if(tot<=f)break;
    due[e]+=f;for(int k=0;k<N;k++){z[k]-=f*Fv[e][k];a[k]+=f*Fv[e][k];}
    int r=f;while(r){int b=-1;for(int x:cells)if(op[x]>0&&(b<0||G[x]<G[b]))b=x;long h=min((long)r,op[b]);op[b]-=h;r-=h;for(int k=0;k<N;k++){z[k]+=h*Fv[b][k];a[k]+=h*Fv[b][k];}}
    t++;}
  double wr=0,mz=0,ma=0,mb=0;for(int cl=0;cl<C;cl++)for(int k=0;k<N;k++){double b=q/c*log(2/w)+ga*A[cl][k];wr=max(wr,fabs(Z[cl][k])/b);if(fabs(Z[cl][k])>mz)mz=fabs(Z[cl][k]),ma=A[cl][k],mb=b;}
  printf("n %.0f q %d T %d (%d functions) c %.4f maker %d f %d classes %d: turns %ld maxPhi %.4f max(Phi-1-q*m) %.1e; end: max|Z|/bound %.4f, max|Z| %.3g A %.3g bound %.3g\n",n,q,T,2*N,c,mk,fm,C,t,mph,inv,wr,mz,ma,mb);
}
