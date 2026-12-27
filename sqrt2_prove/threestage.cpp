// Real fluid local system (beta=2), schedule that beats the relaxation: types r(tiny), A1, A2, B.
// (A1,A2) and (A1,B) build partners of level ~p sqrt(b) on B; then (r,A1) for x1 = f sqrt(a); then (r,B) until closed; then (r,A1),(r,A2) until closed. Prints x_r(A)/sqrt(a).
#include <bits/stdc++.h>
using namespace std;typedef double D;int K=4;D m[4],d[4][4],W[4][4];
D play(int i,int j,D lev,D eps){D big=max(m[i],m[j]),done=0;D x=0;while(done<lev&&W[i][j]>0){D S=0;for(int k=0;k<K;k++)S+=m[k]*(d[i][k]*W[k][j]+d[j][k]*W[k][i]);if(S>=1){printf(" [S>=1 in play (%d,%d), W=%.4f]",i,j,W[i][j]);break;}
  D h=min(eps/big,(lev-done)/big);h=min(h,.02*W[i][j]/(2*(1-S))+1e-9/big);D fi[4],fj[4];for(int k=0;k<K;k++){fi[k]=2*m[j]*d[j][k]*h;fj[k]=2*m[i]*d[i][k]*h;}
  for(int k=0;k<K;k++)if(k!=i&&k!=j){W[i][k]*=exp(-fi[k]);W[k][i]=W[i][k];W[j][k]*=exp(-fj[k]);W[k][j]=W[j][k];}
  W[i][i]*=exp(-2*fi[i]);W[j][j]*=exp(-2*fj[j]);W[i][j]=max(0.,W[i][j]*exp(-fi[j]-fj[i])-2*(1-S)*h);if(W[i][j]<1e-7)W[i][j]=0;W[j][i]=W[i][j];d[i][j]+=h;d[j][i]=d[i][j];done+=h*big;}return done;}
D run(D a,D p,D f,D eps,bool pr){D b=1-a;m[0]=1e-9;m[1]=.03*a;m[2]=.97*a;m[3]=b;for(auto&r:d)for(D&x:r)x=0;for(auto&r:W)for(D&x:r)x=1;
  if(f>0){play(1,2,1-sqrt(b),eps*.01);play(1,3,p*sqrt(b),eps);}D lev=m[3]*d[1][3],w13=W[1][3],x1=f>0?play(0,1,f*sqrt(a),eps*sqrt(a)):0;D z=play(0,3,2,eps*sqrt(a));D x2=play(0,1,2,eps*sqrt(a))+play(0,2,2,eps*sqrt(a));D xA=m[1]*d[0][1]+m[2]*d[0][2];
  if(pr)printf("a %.0e p %.2f f %.3f: A1 level on B %.4f W_A1B %.4f | x1 %.5f outside %.4f x2 %.5f | x(A)/sqrt a = %.5f\n",a,p,f,lev,w13,x1,z,x2,xA/sqrt(a));return xA/sqrt(a);}
int main(){for(D a:{1e-2,1e-3})for(D p:{.5,.9,1.})for(D f:{0.,.01,.07}){if(f==0&&p<1)continue;run(a,p,f,2e-4,true);}}
