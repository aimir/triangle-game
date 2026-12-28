// Model P with the exact product form W = F * rho, rho_ab = max(0, 1 - beta * sum_k m_k d_ak d_kb) (Lemma 1 of smallactive.tex).
// The last type K-1 is the bulk type: its group (all types with the same history) is N, every other group is "active".
#include <bits/stdc++.h>
using namespace std;typedef double db;const int KM=10;
struct Play{int A,B;db amt;};               // type sets; amt = level gained by a vertex of A
struct Sim{int K;db beta,m[KM],d[KM][KM],F[KM][KM],R[KM][KM];int g[KM],G;db M[KM];int rp[KM];
 int rule=0;db lam=.06,mu=.58,clean=.95;     // rules: see freeclaims()
 db maxS=0,maxSstar=0,minP=1e9,thr=1e-4;     // maxS: over open pairs (F>0, rho>0) whose smaller side has open mass >= thr
 int wi=-1,wj=-1;
 void init(int k,db b,const db*ms){K=k;beta=b;for(int i=0;i<K;i++){m[i]=ms[i];g[i]=0;for(int j=0;j<K;j++)d[i][j]=0,F[i][j]=R[i][j]=1;}groups();maxS=0;minP=1e9;}
 void groups(){G=0;for(int i=0;i<K;i++)G=max(G,g[i]+1);for(int x=0;x<G;x++)M[x]=0,rp[x]=-1;for(int i=0;i<K;i++){M[g[i]]+=m[i];if(rp[g[i]]<0)rp[g[i]]=i;}}
 void regroup(int A,int B){map<array<int,3>,int>H;int ng[KM];for(int i=0;i<K;i++){array<int,3>k={g[i],(A>>i)&1,(B>>i)&1};auto it=H.emplace(k,(int)H.size()).first;ng[i]=it->second;}copy(ng,ng+K,g);groups();}
 void rho(){for(int a=0;a<K;a++)for(int b=a;b<K;b++){db s=0;for(int k=0;k<K;k++)s+=m[k]*d[a][k]*d[k][b];R[a][b]=R[b][a]=max(0.,1-beta*s);}}
 db FF(int a,int b)const{return R[a][b]>1e-9?F[a][b]:0;}
 db T(int i,int j)const{db s=0;for(int k=0;k<K;k++)s+=m[k]*d[i][k]*FF(k,j);return s;}
 db S(int i,int j)const{return T(i,j)+T(j,i);}
 db f(int x,int y)const{return FF(rp[x],rp[y]);} db r(int x,int y)const{return R[rp[x]][rp[y]];}
 void setF(int x,int y,db v){if(v<1e-9)v=0;for(int a=0;a<K;a++)for(int b=0;b<K;b++)if((g[a]==x&&g[b]==y)||(g[a]==y&&g[b]==x))F[a][b]=v;}
 db cost(int x,int y)const{return (x==y?.5:1)*M[x]*M[y]*r(x,y);}      // price of lowering F_xy by one
 db claim(int x,int y,db c){db o=cost(x,y)*f(x,y);if(o<=0)return 0;db u=min(c,o);setF(x,y,f(x,y)-u/cost(x,y));return u;}
 // lower the largest F_uy, y in the set Y, all maxima together
 db waterfill(int u,const vector<int>&Y,db c){for(int it=0;it<50&&c>1e-15;it++){db mx=0,nx=0;for(int y:Y)mx=max(mx,f(u,y));if(mx<=0)break;for(int y:Y)if(f(u,y)<mx-1e-12)nx=max(nx,f(u,y));
   db pr=0;for(int y:Y)if(f(u,y)>=mx-1e-12)pr+=cost(u,y);if(pr<=0)break;db dn=min(mx-nx,c/pr);for(int y:Y)if(f(u,y)>=mx-1e-12)setF(u,y,mx-dn);c-=dn*pr;}return c;}
 db scaleall(int x,const vector<int>&Y,db c){db o=0;for(int y:Y)o+=cost(x,y)*f(x,y);if(o<=0)return c;db q=min(1.,c/o);for(int y:Y)setF(x,y,f(x,y)*(1-q));return c-q*o;}
 void freeclaims(int x,int y,db c){int N=g[K-1];
  if(rule==10||rule==11){ // control: first claim all pairs with S > clean (as rule 1c of realgame/), then rule G / rule local
   for(int a=0;a<G&&c>0;a++)for(int b=a;b<G&&c>0;b++)if(f(a,b)>0&&S(rp[a],rp[b])>clean)c-=claim(a,b,c);if(c<=0)return;}
  if(rule==1||rule==11){c-=claim(x,y,c);return;}                         // type-uniform rule
  bool AN=(x==N)!=(y==N);if(!AN&&!(rule==5&&x!=y&&(x==g[K-2]||y==g[K-2]))){claim(x,y,c);return;}int u=x==N?y:x;if(rule==5&&!AN)u=x==g[K-2]?y:x;vector<int>all,act;for(int z=0;z<G;z++){all.push_back(z);if(z!=N)act.push_back(z);}
  if(rule==2){c-=claim(u,N,c);return;}                                    // every star spends on its own bulk pairs only
  if(rule==3){c=scaleall(u,act,c);claim(u,N,c);return;}                   // rule FF: pairs among the stars first, then the bulk
  if(rule==4){if(f(N,N)>0){db c1=(1-mu)*c;db u1=claim(N,N,c1);c-=u1;}claim(u,N,c);return;} // rule D': share 1-mu inside the bulk until that is closed
  if(rule==5){int H=g[K-2];vector<int>st;for(int z:act)if(z!=H)st.push_back(z);if(H==N||u==H){claim(u,N,c);return;} // theorem B of stars.tex, H = type K-2: star u closes its pairs to the active stars, then to H, then the bulk
   if(f(u,H)>0){c=scaleall(u,st,c);c-=claim(u,H,c);}if(c>1e-15)waterfill(u,all,c);return;}
  if(d[rp[u]][K-1]<lam){c-=claim(u,N,c);if(c>1e-15)waterfill(u,all,c);}else waterfill(u,all,c);} // rule G
 void look(){for(int a=0;a<K;a++)for(int b=a;b<K;b++)if(FF(a,b)>0&&min(m[a],m[b])*FF(a,b)*R[a][b]>=thr*1e-3&&min(m[a],m[b])>=thr){db s=S(a,b);if(s>maxS)maxS=s,wi=a,wj=b;}}
 // one play; returns false if nothing was open. noNN: pairs inside N are skipped
 bool play(int A,int B,db amt,db h,bool noNN=true){regroup(A,B);db mB=0;for(int b=0;b<K;b++)if(B>>b&1)mB+=m[b];db mA=0;for(int a=0;a<K;a++)if(A>>a&1)mA+=m[a];
  amt=min(amt,1.5*mB/max(mA,mB));int nn=max(1,(int)ceil(amt*max(1.,max(mA,.3)/mB)/h));db dd=amt/nn/mB;int N=g[K-1];rho();bool any=false;
  for(int t=0;t<nn;t++){vector<array<db,3>>P;bool op=false;for(int x=0;x<G;x++)for(int y=x;y<G;y++){int a=rp[x],b=rp[y];bool pl=((A>>a&1)&&(B>>b&1))||((A>>b&1)&&(B>>a&1));if(!pl||(noNN&&x==N&&y==N)||f(x,y)<=0)continue;
     db s=S(a,b);op=true;P.push_back({(db)x,(db)y,beta*max(0.,1-s)*(x==y?.5:1)*M[x]*M[y]*dd});}
   if(!op)return any;any=true;
   for(auto&p:P){int x=p[0],y=p[1];for(int a=0;a<K;a++)for(int b=0;b<K;b++)if((g[a]==x&&g[b]==y)||(g[a]==y&&g[b]==x))d[a][b]+=dd;}
   rho();for(auto&p:P)freeclaims(p[0],p[1],p[2]);look();if(maxS>1.5)return true;}
  return true;}
 db level(int i)const{db s=0;for(int k=0;k<K;k++)s+=m[k]*d[i][k];return s;}
};
