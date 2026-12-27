// Excess model, per-type version (Maker may use F or W for each neighbour type), with two Breaker rules:
//  rule 0: all free claims between the two played types (the type-uniform rule)
//  rule 1: "needs first": free claims that no end needs are spread uniformly over the open pairs at one end (hedges).
// Need of u at a play uv: the weighted open mass Y_u = sum over open w of weight(w) must fall by 2(1-X_u)nu_v, X_u = sum of nu over neighbours,
// weight(w) = 1-(X_u-T_u(w)), except 1 for the A(X_u) = a0(1-X_u)^2 of open mass with the largest X_u-T_u(w) (reserve).
// Euler steps with local cap.  Model equations only, no statement about the real game.
#include <bits/stdc++.h>
using namespace std; typedef double D; typedef vector<D> V;
static D AP=2,GN=10,NS=1; // hedge a vertex only while nu > 1-NS*X
// GN: how fast surplus or shortage of Y is worked off per level.
// reserve A(X)=a0 (1-X)^AP
#include "atab.h"
static double Ares(double a0,double X){return X>=1?0:AP<0?a0/.35*tabv(ATAB,X):a0*pow(1-X,AP);} // AP<0: tabulated shape
static double ares(double a0,double X){return X>=1?0:AP<0?a0/.35*tabv(aTAB,X):a0*AP*pow(1-X,AP-1);}
static D CAP=getenv("CAP")?atof(getenv("CAP")):20;
static int BS=getenv("BS")?atoi(getenv("BS")):1; // 1: B shrinks with T
static int TZ=0; // 1: T_u(w) in the weights counts the neighbours of u that were open to w when they joined u (later closings give no credit)
struct Sim{int K;D b;int rule;D a0;V m,X,nu;vector<V> d,W,F,B,T0; // B[u][w]: extra average defect of the open w left over after Breaker closed the more dangerous ones
 D neg=0,hed=0,def=0;bool log=false;int cnt=0;
 Sim(D b,V m,int rule,D a0):K(m.size()),b(b),rule(rule),a0(a0),m(m),X(K,0),nu(K,1),d(K,V(K,0)),W(K,V(K,1)),F(K,V(K,1)),B(K,V(K,0)),T0(K,V(K,0)){}
 D T(int i,int j){D s=0;for(int k=0;k<K;k++)s+=m[k]*d[i][k]*W[k][j];return s;}
 D U(int i){D s=0;for(int k=0;k<K;k++)s+=m[k]*W[i][k];return s;}
 // forced-count matrix: F where the pair is still open, else 0 ; typ: use W instead where W<=typ
 D G(int i,int j,D typ){return W[i][j]<=1e-9?0:(W[i][j]<=typ?W[i][j]:F[i][j]);}
 // q = 1-def, f = fraction of type w that lies in the reserve Z (the A(X) of open mass with largest def); returns def at the boundary of Z
 D split(int u,V&q,V&f){q.assign(K,1);f.assign(K,0);vector<pair<D,int>>o;for(int w=0;w<K;w++){D df=min(X[u],max(0.,X[u]-(TZ?T0[u][w]:T(u,w))+B[u][w]));q[w]=max(1-df,0.);o.push_back({-df,w});}
  sort(o.begin(),o.end());D A=Ares(a0,X[u]),b=0;for(auto&r:o){int w=r.second;D mass=m[w]*W[u][w];if(A<=0)break;if(mass<=0)continue;f[w]=min(1.,A/mass);A-=f[w]*mass;b=1-q[w];}return A>0?0:b;}
 D Y(int u){V q,f;split(u,q,f);D s=0;for(int w=0;w<K;w++)s+=m[w]*W[u][w]*(f[w]+(1-f[w])*q[w]);return s;}
 bool play(int i,int j,D dl,D typ=0){ // dl = level increase of i
  D dd=dl/m[j];if(W[i][j]<=1e-9)return false;
  D S1=0,S2=0;for(int k=0;k<K;k++){S1+=m[k]*d[i][k]*G(k,j,typ);S2+=m[k]*d[j][k]*G(k,i,typ);}
  // Maker can only pick an atypical partner that still exists: once the average defect of the open j's at i has reached X_i (all of T_i(j)-B is gone), none is left
  if(rule==1&&CAP>=0){S1=min(S1,CAP*max(0.,T(i,j)-B[i][j]));S2=min(S2,CAP*max(0.,T(j,i)-B[j][i]));}
  D S=S1+S2,th=S>1?1/S:1,v=1-th*S,c=v,hi=0,hj=0,pb[2],pp[2]={0,0},qa[2]={0,0};
  if(rule==1&&v>0){D R[2];int e[2]={i,j};
   for(int z=0;z<2;z++){int u=e[z],w0=e[1-z];V p,f;D bd=split(u,p,f),P=0,fo=0,um=0,ua=0,y=0,xx=min(1.,X[u]);
    for(int w=0;w<K;w++){D om=m[w]*W[u][w];um+=om;ua+=om*p[w];y+=om*(f[w]+(1-f[w])*p[w]);P+=om*(1-f[w])*max(0.,nu[w0]-W[w0][w]);fo+=m[w]*d[w0][w]*G(u,w,typ)*th*p[w];}
    P+=ares(a0,xx)*nu[w0]*bd; // the reserve shrinks
    D ex=y-(1-b/2*(2*xx-xx*xx));R[z]=max(0.,(b*(1-xx)*nu[w0]+GN*ex-P)/b-fo);
    pb[z]=max(ua/max(um,1e-12),1e-6);pp[z]=max(max(p[w0],1-max(0.,X[u]-max((z?S2:S1)*th,TZ?T0[u][w0]:0.))),1e-6);qa[z]=p[w0];}
   // smallest c in [0,v] with c+hi+hj <= v, where hz = max(0,(Rz-c ppz)/pbz) covers the rest of the need of end z; else the c with least shortage
   auto H=[&](int z,D c){return max(0.,(R[z]-c*pp[z])/pb[z]);};auto g=[&](D c){return c+H(0,c)+H(1,c)-v;};
   if(g(0)<=0)c=0;else{V cs={0,v};for(int z=0;z<2;z++){D q=R[z]/pp[z];if(q>0&&q<v)cs.push_back(q);}sort(cs.begin(),cs.end());D bc=0,bg=g(0);bool ok=false;
    for(size_t t=1;t<cs.size();t++){D g0=g(cs[t-1]),g1=g(cs[t]);if(g1<=0){c=cs[t-1]+(cs[t]-cs[t-1])*g0/(g0-g1);ok=true;break;}if(g1<bg)bg=g1,bc=cs[t];}
    if(!ok){c=bc;if(bg>1e-3){def+=bg*dl*m[i];if(log&&cnt++%40==0&&cnt<800){D xi=0,xj=0;for(int k=0;k<K;k++)xi+=m[k]*d[i][k],xj+=m[k]*d[j][k];
     printf("   short: play %d-%d levels %.3f %.3f X %.3f %.3f nu %.3f %.3f T_i(j) %.3f T_j(i) %.3f free %.3f needs %.3f %.3f weights %.2f/%.2f %.2f/%.2f missing %.3f U %.3f %.3f\n",i,j,xi,xj,X[i],X[j],nu[i],nu[j],S1,S2,v,R[0],R[1],pp[0],pb[0],pp[1],pb[1],bg,U(i),U(j));}}}}
   bool fl[2];for(int z=0;z<2;z++)fl[z]=nu[e[z]]>max(1-NS*X[e[z]],0.)-1e-12;
   for(int z=0;z<2;z++)if(!fl[z])c=fl[1-z]?min(v,max(c,R[z]/pp[z])):v; // an end with enough hedges is served by claims useful to both ends
   hi=H(0,c);hj=H(1,c);D l=v-c;if(hi+hj>l){D s=hi+hj>1e-12?l/(hi+hj):0;hi*=s;hj*=s;}
   else{D r=l-hi-hj;if(fl[0]&&fl[1])hi+=r/2,hj+=r/2;else if(fl[0])hi+=r;else if(fl[1])hj+=r;else c+=r;}
  }
  vector<V> N=W;
  for(int k=0;k<K;k++){D a=b*th*m[j]*dd*d[j][k]*G(i,k,typ);N[i][k]-=a;N[k][i]=N[i][k];}
  for(int k=0;k<K;k++){D a=b*th*m[i]*dd*d[i][k]*G(j,k,typ);N[j][k]-=a;N[k][j]=N[j][k];}
  for(auto&r:N)for(auto&x:r)if(x<0){neg=min(neg,x);x=0;}
  D w=N[i][j]-b*c*dd;if(w<=1e-9)return false;if(rule==1)for(int z=0;z<(i==j?1:2);z++){int u=z?j:i,o=z?i:j;D g=b*c*dd*(pp[z]-qa[z])/w;if(g>0)B[u][o]=min(1.,B[u][o]+g);}D f=N[i][j]>0?w/N[i][j]:0;N[i][j]=N[j][i]=w;F[i][j]*=f;F[j][i]=F[i][j];
  int e[2]={i,j};D hh[2]={hi,hj},dls[2]={m[j]*dd,m[i]*dd};
  for(int z=0;z<(i==j?1:2);z++)if(hh[z]>0){int u=e[z];D um=0;for(int k=0;k<K;k++)um+=m[k]*N[u][k];D g=um>1e-9?exp(-b*hh[z]*dls[z]/um):0;hed+=hh[z]*dls[z]*m[u];
   for(int k=0;k<K;k++){D q=k==u?g*g:g;N[u][k]*=q;N[k][u]=N[u][k];F[u][k]*=q;F[k][u]=F[u][k];}nu[u]*=g;}
  D ni=nu[i],nj=nu[j];X[i]+=nj*dls[0];if(i!=j)X[j]+=ni*dls[1];
  for(int k=0;k<K;k++){T0[i][k]+=W[j][k]*dls[0];if(i!=j)T0[j][k]+=W[i][k]*dls[1];}
  if(rule==1&&BS){ // later closings between N(u) and w shrink every T_u(w) in proportion, hence also the drop B of its average
   for(int u=0;u<K;u++)for(int w=0;w<K;w++)if(B[u][w]>0){D o=0,nn=0;for(int k=0;k<K;k++){o+=m[k]*d[u][k]*W[k][w];nn+=m[k]*d[u][k]*N[k][w];}if(o>1e-12)B[u][w]*=min(1.,nn/o);}}
  W=N;d[i][j]+=dd;d[j][i]=d[i][j];return true;}
};
