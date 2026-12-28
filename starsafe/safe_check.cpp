// Lemma "safe" of starsafe.tex: random tiny stars from clones of every type of the position P against the rule of the proof (free claims only). Prints (max S - (1-eta))/eps over open pairs; must be < 0 up to step errors.
// Control: with theta = 1.1 the greedy orders should exceed 0.
#include <bits/stdc++.h>
using namespace std;typedef double db;enum{K,Q,W1,W2,L,M,N1,N2,NT};
int main(int c,char**v){db be=atof(v[1]),eta=atof(v[2]),eps=atof(v[3]),th=atof(v[4]);int runs=atoi(v[5]);bool P0=c>6&&!strcmp(v[6],"P0");db nu=eta+eps,mu=sqrt(nu)*eps,w=th*be*nu*eps,x=(1-nu)/2,m0=1/32.;
 db m[NT]={mu,mu,w,w,m0,m0,m0,m0},d[NT][NT]={},F[NT][NT]={};auto s=[&](int a,int b){d[a][b]=d[b][a]=x/m0;};s(K,L);s(Q,M);s(W1,N1);s(W2,N2);auto o=[&](int a,int b){F[a][b]=F[b][a]=1;};o(K,Q);o(K,W1);o(K,W2);o(Q,W1);o(Q,W2);o(K,M);o(K,N1);o(Q,L);o(Q,N2);o(L,W1);o(M,W2);
 mt19937 g(7);auto U=[&]{return uniform_real_distribution<db>(0,1)(g);};
 for(int u:{K,W1,L,N1}){db worst=-1e9;for(int r=0;r<runs;r++){db X[NT],f[NT],KK[NT]={},pr[NT];for(int k=0;k<NT;k++)X[k]=m[k]*d[u][k],f[k]=F[u][k],pr[k]=pow(U(),3)+1e-3;for(int k=0;k<NT;k++)for(int l=0;l<NT;l++)KK[l]+=X[k]*d[k][l];
  auto rho=[&](int l){return P0?1.:max(0.,1-be*KK[l]);};auto fb=[&](int l){return rho(l)>1e-12?f[l]:0.;};auto S=[&](int k){db t=0;for(int l=0;l<NT;l++)t+=X[l]*F[l][k]+m[l]*d[k][l]*fb(l);return t;};
  bool gr=r%2;int cur=-1;for(int it=0;it<200000;it++){vector<int>op;for(int k=0;k<NT;k++)if(fb(k)>0)op.push_back(k);if(op.empty())break;for(int k:op)worst=max(worst,(S(k)-(1-eta))/eps);
   if(cur<0||fb(cur)<=0||U()<.02){db tot=0;for(int k:op)tot+=pr[k];db z=U()*tot;cur=op.back();for(int k:op){z-=pr[k];if(z<=0){cur=k;break;}}if(gr&&U()<.5){db b=-1;for(int k:op)if(S(k)>b)b=S(k),cur=k;}}
   db dt=(cur>=L?2e-4:eps/400);db B=be*max(0.,1-S(cur))*dt;X[cur]+=dt;for(int l=0;l<NT;l++)KK[l]+=dt*d[cur][l];
   int ord[3]={cur,-1,-1};if(u==K&&cur==Q)ord[0]=W1,ord[1]=W2,ord[2]=Q;for(int q=0;q<3&&B>0;q++){int l=ord[q];if(l<0||f[l]<=0)continue;db cs=m[l]*max(rho(l),1e-12),a=min(B,cs*f[l]);f[l]-=a/cs;if(f[l]<1e-9)f[l]=0;B-=a;}}
  }printf("beta %g eta %g eps %g theta %g %s clone of %d: max excess/eps %.4f\n",be,eta,eps,th,P0?"P0":"P",u,worst);}}
