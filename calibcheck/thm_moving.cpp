// Test of the version with functions that change in time (REPORT.md, Theorem A): lambda_F = w exp(ka Z - ga ka A - 2 q ka V), ga = 39 c, c <= 1/78.
// After every turn a vertex moves in or out of one of the sets with probability PM (adversarial choice: the vertex of the pair with the smallest G when PM<0).
// Family: +-F_ij, F_ij = sym. indicator of X_i x X_j, i<=j, for m fixed random sets. All functions summed explicitly.
// usage: thm_vertex n q m c maker fmode wmode extra seed
// maker: 0 smallest G inside X_0 x X_1 (then anywhere), 1 smallest G everywhere, 2 random, 3 smallest G at a star, 4 largest excess function
// fmode: 0 f=q, 1 f random in 0..q, 2 f=q or 0 by blocks ; wmode: 0 w=1, 1 random, 2 w=.2q/f if f>=.2q else 0
// extra: number of adversarial "other claims" per turn (on pairs with the smallest G inside the target), made before the free ones
#include <bits/stdc++.h>
using namespace std;
typedef float R;
int main(int ac,char**av){
  int n=atoi(av[1]),q=atoi(av[2]),m=atoi(av[3]);double c=atof(av[4]);int mk=atoi(av[5]),fm=atoi(av[6]),wm=atoi(av[7]),extra=atoi(av[8]);
  mt19937_64 g(atoi(av[9]));uniform_real_distribution<double>U(0,1);
  vector<vector<R>> X(m,vector<R>(n));
  for(int i=0;i<m;i++){double p=i<m/2?.5:(i<3*m/4?.2:.06);for(int v=0;v<n;v++)X[i][v]=U(g)<p;}
  int NF=m*(m+1)/2;double w=1./(2*NF),ka=c/q,ga=39*c;
  vector<double>Z(m*m,0),A(m*m,0),V(m*m,0);double PM=getenv("PM")?atof(getenv("PM")):.05;double COMP=getenv("COMP")?atof(getenv("COMP")):2;long moves=0;
  vector<char>op(n*n,0);long nop=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)op[i*n+j]=1,nop++;
  vector<R>G(n*n),L(m*m),B(m*n);
  auto F=[&](int i,int j,int x,int y){return X[i][x]*X[j][y]+X[i][y]*X[j][x];};
  double worstInv=-1e9,worstRatio=0,worstPhi=0,maxZ=0,atA=0;int bi=0,bj=0;long t=0;double mprev=0;double worstMono=-1e9;
  vector<pair<R,int>>cand;
  while(1){
    double Phi=0;
    for(int i=0;i<m;i++)for(int j=i;j<m;j++){double z=Z[i*m+j],a=A[i*m+j];double co=COMP*q*ka*V[i*m+j];double lp=w*exp(ka*z-ga*ka*a-co),lm=w*exp(-ka*z-ga*ka*a-co);Phi+=lp+lm;
      double d=ka*(lp-lm);L[i*m+j]=L[j*m+i]=d; if(i==j)L[i*m+j]=2*d;
      double bd=q/c*log(2/w)+ga*a+2*q*V[i*m+j];double r=fabs(z)/bd;if(r>worstRatio){worstRatio=r;}
      if(fabs(z)>maxZ){maxZ=fabs(z);atA=a;bi=i;bj=j;}}
    // G(x,y)=sum_{i<=j} d_ij (Xi(x)Xj(y)+Xi(y)Xj(x)) ; for i==j F=2 Xi Xi
    fill(B.begin(),B.end(),0);
    for(int i=0;i<m;i++)for(int k=0;k<m;k++){R l=L[i*m+k];if(l!=0)for(int v=0;v<n;v++)B[i*n+v]+=l*X[k][v];}
    double mn=1e18;
    for(int x=1;x<n;x++){R*gx=&G[x*n];fill(gx,gx+x,0);for(int i=0;i<m;i++)if(X[i][x])for(int y=0;y<x;y++)gx[y]+=B[i*n+y];
      for(int y=0;y<x;y++)if(op[x*n+y]&&gx[y]<mn)mn=gx[y];}
    worstPhi=max(worstPhi,Phi);worstInv=max(worstInv,Phi-1-q*mn);
    // Maker
    int e=-1;double be=1e18;
    if(mk==2){do{int x=g()%n,y=g()%n;if(x<y)swap(x,y);e=x*n+y;}while(!op[e]);}
    else{ int I=0,J=1;if(mk==4){I=bi;J=bj;}
      for(int pass=0;pass<2&&e<0;pass++)for(int x=1;x<n;x++)for(int y=0;y<x;y++)if(op[x*n+y]){
        if(!pass){if((mk==0||mk==4)&&F(I,J,x,y)==0)continue;if(mk==3&&y!=0&&y!=1)continue;}
        if(G[x*n+y]<be){be=G[x*n+y];e=x*n+y;}}}
    op[e]=0;nop--;
    // other claims
    for(int k=0;k<extra;k++){int x=g()%n,y=g()%n;if(x<y)swap(x,y);if(x!=y&&op[x*n+y]&&(k%2||F(0,1,x,y)>0)){op[x*n+y]=0;nop--;}}
    int f=q;if(fm==1)f=g()%(q+1);if(fm==2)f=((t/50)%2)?0:q;
    if(nop<=f)break;
    double om=1;if(wm==1)om=U(g);if(wm==2)om=f>=.2*q?.2*q/f:0;
    cand.clear();for(int x=1;x<n;x++)for(int y=0;y<x;y++)if(op[x*n+y])cand.push_back({G[x*n+y],x*n+y});
    if(f){nth_element(cand.begin(),cand.begin()+f-1,cand.end());}
    for(int i=0;i<m;i++)for(int j=i;j<m;j++){double s=0;for(int k=0;k<f;k++)s+=F(i,j,cand[k].second/n,cand[k].second%n);
      double fe=F(i,j,e/n,e%n);Z[i*m+j]+=om*(s-f*fe);A[i*m+j]+=om*(s+f*fe);}
    for(int k=0;k<f;k++)op[cand[k].second]=0;nop-=f;
    if(U(g)<fabs(PM)){int i=g()%m,v=g()%n;if(PM<0){R b=1e18;for(auto&p:cand)if(op[p.second]&&p.first<b)b=p.first,v=p.second/n;i=g()%2;}X[i][v]=1-X[i][v];moves++;for(int j=0;j<m;j++){int a=min(i,j),b=max(i,j);V[a*m+b]+=i==j?2:1;}}
    t++;
  }
  double bd=q/c*log(2/w);
  printf("PM %.3f COMP %.1f moves %ld ",PM,COMP,moves);printf("n %d q %d m %d c %.4f maker %d f %d w %d extra %d: turns %ld maxPhi %.4f max(Phi-1-q*m) %.2e  max|Z|/bound %.4f  max|Z| %.0f (A there %.0f, bound %.0f, first term %.0f)\n",n,q,m,c,mk,fm,wm,extra,t,worstPhi,worstInv,worstRatio,maxZ,atA,bd+ga*atA,bd);
}
