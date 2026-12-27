// Check 2b: OPTIMAL adaptive adversary by dynamic programming (nu on a log grid rounded DOWN = in the adversary's favour, so values
// are upper bounds on the true optimum up to float error).
// State (m,j,l): |U|, |A cap U|, nu>=exp(-l*dl). Adversary moves: stop, delete an A element, delete a non-A element, request a hedge.
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){int M=atoi(v[1]);double worst=0,worst2=0;long viol=0,viol2=0,tests=0,tests2=0;double sl=0,sl2=0;
 double dl=0.0005;int L=(int)(6/dl);
 vector<double>V;string w1,w2;
 for(int a:{3,5,8,12,16,20}) if(a<=M) for(double eps:{0.05,0.1,0.2,0.3}) {
  auto run=[&](auto win,int m0,int j0){ // returns optimal prob
   vector<double>f((size_t)(m0+1)*(j0+1)*(L+2),0);auto id=[&](int m,int j,int l){return ((size_t)m*(j0+1)+j)*(L+2)+l;};
   for(int m=0;m<=m0;m++)for(int j=0;j<=min(j0,m);j++)for(int l=L+1;l>=0;l--){ // l==L+1 means nu=0
     double nu=l>L?0:exp(-l*dl);double b=0;
     if(m>0&&win(nu,j))b=1;
     else if(m>0){ if(j<m)b=max(b,f[id(m-1,j,l)]); if(j>0)b=max(b,f[id(m-1,j-1,l)]);
       int l2=(m==1||l>L)?L+1:min(L+1,l+(int)ceil(-log(1-1.0/m)/dl-1e-9));
       double h=(j?double(j)/m*f[id(m-1,j-1,l2)]:0)+(j<m?double(m-j)/m*f[id(m-1,j,l2)]:0); b=max(b,h);}
     f[id(m,j,l)]=b;}
   return f[id(m0,j0,0)];};
  for(double rho:{0.1,0.2,0.3,0.5,0.7,0.9}){ if((rho+eps)>1)continue;
   double p=run([&](double nu,int j){return nu<=rho+1e-12&&j>=(rho+eps)*a-1e-9;},M,a),B=exp(-2*eps*eps*a);tests++;
   if(p>B){viol++;printf("VIOL part1 a=%d eps=%g rho=%g p=%g bound=%g\n",a,eps,rho,p,B);}
   if(p/B>sl){sl=p/B;char s[200];sprintf(s,"a=%d eps=%g rho=%g p=%.4g bound=%.4g",a,eps,rho,p,B);w1=s;}}
  for(int j0:{a,a/2}){double p=run([&](double nu,int j){return j>nu*j0+2*eps*a+1e-9;},M,j0),B=min(1.0,(1+1/eps)*exp(-2*eps*eps*a));tests2++;
   if(p>B){viol2++;printf("VIOL part2 a=%d j0=%d eps=%g p=%g bound=%g\n",a,j0,eps,p,B);}
   if(p/B>sl2){sl2=p/B;char s[200];sprintf(s,"a=%d j0=%d eps=%g p=%.4g bound=%.4g",a,j0,eps,p,B);w2=s;}}
 }
 printf("M=%d part1: %ld tests, %ld violations, largest p/bound %.3f (%s)\n",M,tests,viol,sl,w1.c_str());
 printf("M=%d part2: %ld tests, %ld violations, largest p/bound %.3f (%s)\n",M,tests2,viol2,sl2,w2.c_str());}
