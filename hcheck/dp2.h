// P0 (no credit), two macro types Z (mass s), F (mass 1-s). Tiny star u in environment (Fzz,Fzf,Fff, dzz,dzf,dff):
// W(i,j,k) = largest open share phi_F at which Breaker survives, given levels x_Z=i h, x_F=j h of u on Z,F and phi_Z=k/NP. -1: lost for every phi_F.
#pragma once
#include <bits/stdc++.h>
using namespace std;typedef double db;
struct Env{db s,be,F[2][2],d[2][2];};
struct Star{int N,NP;db h;vector<float>w;Env e;db m[2];
 Star(int n,int np):N(n),NP(np),h(1./n){w.resize((size_t)(NX()+1)*(NX()+1)*(NP+1));}
 int NX()const{return (int)(1.7*N);}   // S>=1 is reached before unless F is small; beyond the table: see edge()
 float&at(int i,int j,int k){return w[((size_t)i*(NX()+1)+j)*(NP+1)+k];}
 db get(int i,int j,db z){if(z<=1e-9)return at(i,j,0);db y=z*NP;int k=min(NP-1,(int)y);db t=y-k;db a=at(i,j,k),b=at(i,j,k+1);if(k==0){if(b<-.5)return -1;db c=at(i,j,min(2,NP));db a0=c<-.5?b:min(a,2*b-c);return a0+(b-a0)*t;}if(a<-.5||b<-.5)return -1;return a+(b-a)*t;}
 void solve(const Env&E){e=E;m[0]=e.s;m[1]=1-e.s;int X=NX();
  for(int t=2*X;t>=0;t--)for(int i=max(0,t-X);i<=min(X,t);i++){int j=t-i;for(int k=0;k<=NP;k++)at(i,j,k)=cell(i,j,k);}}
 // S at pair (u,b), midpoint of a step on a
 db S(int b,db x0,db x1,db pz,db pf){return x0*e.F[0][b]+x1*e.F[1][b]+m[0]*e.d[b][0]*pz+m[1]*e.d[b][1]*pf;}
 db cell(int i,int j,int k){int X=NX();db pz=(db)k/NP,x0=i*h,x1=j*h;
  if(i>=X||j>=X){return k>0?-1:0;}  // pessimistic for Breaker at the far edge
  // g(pf)=best value after the step when phi_F=pf (decreasing in pf); largest pf with g(pf)>=pf by bisection
  auto gF=[&](db pf){db s=S(1,x0,x1+h/2,pz,pf);if(s>=1)return -1.;db b=e.be*(1-s)*h,best=-1;for(int q=0;q<=6;q++){db p=min(b*q/6,m[0]*pz);db v=get(i,j+1,pz-p/m[0]);if(v<-.5)continue;best=max(best,v+(b-p)/m[1]);}return best;};
  auto gZ=[&](db pf){db s=S(0,x0+h/2,x1,pz,pf);if(s>=1)return -1.;db b=e.be*(1-s)*h,best=-1;for(int q=0;q<=6;q++){db p=min(b*q/6,m[0]*pz);db v=get(i+1,j,pz-p/m[0]);if(v<-.5)continue;best=max(best,v+(b-p)/m[1]);}return best;};
  auto bis=[&](auto&g){db lo=0,hi=4;if(g(4)>=4)return 4.;for(int it=0;it<14;it++){db c=(lo+hi)/2;if(g(c)>=c)lo=c;else hi=c;}return lo;};
  db WF=bis(gF);   // 0 if phi_F must be 0 already (then Maker cannot play F)
  if(k==0)return WF;
  if(gZ(0)<-.5)return -1;
  db WZ=bis(gZ);
  return min(WF,WZ);}
 // slack of a star from u with levels (x0,x1), open shares (pz,pf): W - pf (bilinear in x)
 db slack(db x0,db x1,db pz,db pf){db a=x0/h,b=x1/h;int i=(int)a,j=(int)b;db u=a-i,v=b-j;auto g=[&](int p,int q){return get(p,q,pz);};db r=(1-u)*(1-v)*g(i,j)+u*(1-v)*(u>0?g(i+1,j):0)+(1-u)*v*(v>0?g(i,j+1):0)+u*v*(u*v>0?g(i+1,j+1):0);return r-pf;}
};
