// Check 3b: Psi_t<=Psi_{t-1} is claimed from ANY state. Hill-climb over arbitrary small states (graph, real deficits, g, Maker edge) to maximise
// normalised increase (Psi_t-Psi_{t-1})/(lam*g*m_{t-1}); lam q = eps^2/C. C=32 is the lemma's hypothesis; smaller C shows where it starts to fail.
#include <bits/stdc++.h>
using namespace std;typedef double db;mt19937_64 R;
struct St{int n,g;vector<vector<char>>un;vector<db>D;int u,w;};
db U(){return (R()>>11)*0x1.0p-53;}
db ev(const St&s0,db lam,int q,db eps){St s=s0;int n=s.n;if(!s.un[s.u][s.w])return -1e9;vector<int>dg(n,0);for(int i=0;i<n;i++)for(int j=0;j<n;j++)dg[i]+=s.un[i][j];
 auto P=[&](int v){return dg[v]?exp(lam*s.D[v]):0.0;};
 auto best=[&](int&a,int&b){db m=-1;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(s.un[i][j]){db x=P(i)+P(j);if(x>m){m=x;a=i;b=j;}}return m;};
 int a,b;db m0=best(a,b),ph0=0,ph1=0;for(int i=0;i<n;i++)ph0+=P(i);
 auto take=[&](int a,int b){s.un[a][b]=s.un[b][a]=0;dg[a]--;dg[b]--;};
 take(s.u,s.w);s.D[s.u]+=(1-eps)*s.g;s.D[s.w]+=(1-eps)*s.g;
 for(int k=0;k<s.g;k++){if(best(a,b)<0)return -1e9;take(a,b);s.D[a]--;s.D[b]--;}
 db m1=max(0.0,best(a,b));for(int i=0;i<n;i++)ph1+=P(i);
 return (ph1-ph0+4*lam*q/eps*(m1-m0))/(lam*s.g*m0);}
int main(int c,char**v){R.seed(atoi(v[1]));
 for(db eps:{0.1,0.3,0.6})for(db C:{32.0,8.0,2.0,0.5,0.1}){db top=-1e9;long ev_=0;St bs;
  for(int rs=0;rs<120;rs++){int q=1+R()%8;St s;s.n=4+R()%9;s.g=1+R()%q;db p=0.2+0.8*U(),lam=eps*eps/(C*q);s.un.assign(s.n,vector<char>(s.n,0));
   for(int i=0;i<s.n;i++)for(int j=0;j<i;j++)s.un[i][j]=s.un[j][i]=U()<p;db sp=(R()%3==0?0:R()%2?2.0*q:3/lam);for(int i=0;i<s.n;i++)s.D.push_back(sp*U());s.u=0;s.w=1;s.un[0][1]=s.un[1][0]=1;
   db cur=ev(s,lam,q,eps);
   for(int it=0;it<1500;it++){St t=s;int k=R()%4;if(k==0){int i=R()%s.n,j=R()%s.n;if(i==j)continue;t.un[i][j]=t.un[j][i]=!t.un[i][j];}else if(k==1){t.D[R()%s.n]+=(U()-0.5)*(R()%2?q:1/lam);}else if(k==2){t.g=1+R()%q;}else{int i=R()%s.n,j=R()%s.n;t.D[i]=t.D[j];}
     db x=ev(t,lam,q,eps);ev_++;if(x>=cur){cur=x;s=t;}}
   if(cur>top){top=cur;bs=s;}}
  printf("eps=%.1f lam*q=eps^2/%-4g evals=%ld max (dPsi)/(lam g m)=%+.4f %s (n=%d g=%d)\n",eps,C,ev_,top,top>1e-9?"INCREASES":"never increases",bs.n,bs.g);}}
