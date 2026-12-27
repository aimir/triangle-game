// Checks two counterexamples to inequality (P) of REDUCTION.md: long double RK4, written from the model definition only.
#include <cstdio>
#include <cmath>
#include <vector>
#include <algorithm>
using namespace std; typedef long double L; typedef vector<vector<L>> M;
int K; vector<L> m; M D,W; L maxS, minW;
L S_(const M&d,const M&w,int i,int j){L s=0;for(int k=0;k<K;k++)s+=m[k]*(d[i][k]*w[k][j]+d[j][k]*w[k][i]);return s;}
M rhs(const M&d,const M&w,int i,int j){M g(K,vector<L>(K,0));auto add=[&](int a,int b,L v){g[a][b]+=v;if(a!=b)g[b][a]+=v;};
 add(i,j,-2*(1-S_(d,w,i,j)));                                   // free (i!=j here)
 for(int k=0;k<K;k++){add(j,k,-2*m[i]*d[i][k]*w[j][k]*(k==j?2:1));add(i,k,-2*m[j]*d[j][k]*w[i][k]*(k==i?2:1));}
 return g;}
void play(int i,int j,L tot,int n){L h=tot/n;auto ax=[&](const M&a,const M&b,L c){M r=a;for(int p=0;p<K;p++)for(int q=0;q<K;q++)r[p][q]+=c*b[p][q];return r;};
 auto dp=[&](L c){M r=D;r[i][j]+=c;r[j][i]+=c;return r;};
 L pl=0;for(int s=0;s<n;s++){if(W[i][j]+min((L)0,h*rhs(D,W,i,j)[i][j])<=0)break;pl+=h;maxS=max(maxS,S_(D,W,i,j));M a=rhs(D,W,i,j),b=rhs(dp(h/2),ax(W,a,h/2),i,j),c=rhs(dp(h/2),ax(W,b,h/2),i,j),e=rhs(dp(h),ax(W,c,h),i,j);
  for(int p=0;p<K;p++)for(int q=0;q<K;q++){W[p][q]+=h/6*(a[p][q]+2*b[p][q]+2*c[p][q]+e[p][q]);minW=min(minW,W[p][q]);}D=dp(h);}if(pl<tot*(1-1e-9L))printf("   [play %d-%d stopped at %.6Lf of plan]\n",i,j,pl/tot);}
void init(vector<L> mm){m=mm;K=m.size();D=M(K,vector<L>(K,0));W=M(K,vector<L>(K,1));maxS=0;minW=1;}
L x(int i){L s=0;for(int k=0;k<K;k++)s+=m[k]*D[i][k];return s;}
void rep(const char*t,int j,int k){L u=0,T=0,Tb=0;for(int r=0;r<K;r++){u+=m[r]*W[r][j]*W[r][k];T+=m[r]*D[j][r]*W[r][k];Tb+=m[r]*D[k][r]*W[r][j];}
 printf("%s (P)-1=%.5Le  T_j(k)=%.5Le x_k=%.6Lf u=%.6Lf W_jk=%.4Lf S=%.6Lf maxS=%.5Lf minW=%.1Le\n",t,T+x(k)+sqrtl(u)-1,T,x(k),u,W[j][k],T+Tb,maxS,minW);}
int main(){for(int n:{500,2000,8000}){L e=1e-3L,eta=12*e,p=2*eta*e+2*e*e,t=1e-15L;init({1-2*p-2*t,p,p,t,t});L d=(1-eta)/m[0];play(1,0,d,n);play(2,0,d,n);play(3,1,e/p,n);play(4,2,e/p,n);printf("n=%d ",n);rep("small",3,4);}
 for(int n:{2000,8000,32000}){L t=1e-12L,A=1.445e-4L;init({.3792L,1-.3792L-A-2*t,A,t,t});play(2,0,.21204L/m[0],n);play(4,1,.38410L/m[1],n);play(4,0,.39733L/m[0],n);play(2,1,.77210L/m[1],n);play(3,2,.003690L/m[2],n);printf("n=%d ",n);rep("big  ",3,4);
  if(n==32000)for(int i=0;i<K;i++){printf("  x=%.5Lf U=%.5Lf (1-x)^2=%.5Lf |",x(i),[&]{L s=0;for(int k=0;k<K;k++)s+=m[k]*W[i][k];return s;}(),(1-x(i))*(1-x(i)));}}puts("");}
