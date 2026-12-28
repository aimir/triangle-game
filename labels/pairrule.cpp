// P0, pair rule, beta=2: small sets V_1..V_n (rest Phi). Sequence of pair plays each to closure (or partial fraction), then star from tiny y (or u in V_i) playing V's in some order to closure, then Phi. margin=(1-x)^2 - (1-sum) at the start of Phi phase (S=x_total exactly if all closed inside).
#include <bits/stdc++.h>
using namespace std;typedef double db;
int n;db m[12],d[12][12],F[12][12];db be=2;
db S(int i,int j){db s=0;for(int k=0;k<n;k++)s+=m[k]*(d[i][k]*F[k][j]+d[j][k]*F[k][i]);return s;}
db H=2e-3;
// play pair until F_ij<=target ; RK2
bool play(int i,int j,db tgt){ // rate: dF=-be(1-S)dd
  while(F[i][j]>tgt+1e-15){db F0=F[i][j],d0=d[i][j];db k1=be*(1-S(i,j));if(k1<=0)return false;db h=H/2; db rem=(F0-tgt)/k1; 
    auto ev=[&](db dd,db dF){d[i][j]=d[j][i]=d0+dd;F[i][j]=F[j][i]=F0-dF;db r=be*(1-S(i,j));d[i][j]=d[j][i]=d0;F[i][j]=F[j][i]=F0;return r;};
    db hh=min(h,rem*1.0);
    for(int it=0;it<3;it++){db k2=ev(hh/2,k1*hh/2),k3=ev(hh/2,k2*hh/2),k4=ev(hh,k3*hh);db K=(k1+2*k2+2*k3+k4)/6;if(F0-K*hh<tgt||hh<h){db hn=(F0-tgt)/K;if(hn<=h&&fabs(hn-hh)>1e-16&&it<2){hh=hn;continue;}}
      d[i][j]=d[j][i]=d0+hh;F[i][j]=F[j][i]=max(tgt,F0-K*hh);if(F[i][j]-tgt<1e-13)F[i][j]=F[j][i]=tgt;break;}
  }return true;}
// star from tiny set: index n is y with mass 0
db star(int from,const vector<int>&ord){ // copy of type 'from' (-1 = fresh)
  int y=n;m[y]=0;for(int k=0;k<n;k++){d[y][k]=d[k][y]=from<0?0:d[from][k];F[y][k]=F[k][y]=from<0?1:F[from][k];}d[y][y]=0;F[y][y]=1;n++;bool ok=true;for(int k:ord){ok=ok&&play(y,k,0);}n--;
  if(!ok)return -1;db x=0,op=1;for(int k=0;k<n;k++)x+=m[k]*d[y][k],op-=m[k];return (1-x)*(1-x)*be/2-op-(be/2-1)*0;}
int main(int c,char**v){int seed=atoi(v[1]);db tot=atof(v[2]);int N=atoi(v[3]);int trials=atoi(v[4]);mt19937 r(seed);H=atof(v[5]);
  db best=9;for(int t=0;t<trials;t++){n=N;db s=0;for(int i=0;i<n;i++){m[i]=.2+(r()%1000)/1000.;s+=m[i];}for(int i=0;i<n;i++){m[i]*=tot/s;for(int j=0;j<n;j++)d[i][j]=0,F[i][j]=1;}
    vector<pair<int,int>>P;for(int i=0;i<n;i++)for(int j=i;j<n;j++)P.push_back({i,j});shuffle(P.begin(),P.end(),r);bool ok=true;for(auto&p:P)ok=ok&&play(p.first,p.second,0);if(!ok){printf("WIN inside\n");continue;}
    for(int f=-1;f<n;f++){vector<int>o(n);iota(o.begin(),o.end(),0);if(f>=0)o.clear();db b=9;int cnt=0;do{b=min(b,star(f,o));}while(next_permutation(o.begin(),o.end())&&++cnt<120);
      if(b<best){best=b;printf("t %d from %d margin %.4e  m:",t,f,b);for(int i=0;i<n;i++)printf(" %.3f",m[i]);printf(" order");for(auto&p:P)printf(" %d%d",p.first,p.second);puts("");}}}
}
