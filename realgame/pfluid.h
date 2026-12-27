// Pessimistic fluid game ("P"): m masses, d Maker density, W open share, F share surviving FREE (random) claims. Units: beta=q^2/n, level=degree/q.
// A play (A,B) of type sets raises d_ab, a in A, b in B. Forced claims: computed with F wherever W>0 (Maker may pick atypical pairs, separately per neighbour type).
// Free claims beta(1-S^F) may go ANYWHERE. Types that have had the same history are one group: Breaker cannot tell them apart.
#include <bits/stdc++.h>
using namespace std;typedef double db;const int KM=12;
struct Pl{int A,B;db amt;};   // amt = level gained by a vertex of A
struct St{function<void(const St&)>hook;int K;db beta,m[KM],d[KM][KM],W[KM][KM],F[KM][KM];int g[KM];db maxS,maxSD;int sdi,sdK;db lam;int rule;int chunks=6;db kap=.003,clean=.95;/* pairs with S>clean are claimed first */ db cleaned=0;db wasted;
 void init(int k,db b,const db*ms){K=k;beta=b;for(int i=0;i<K;i++){m[i]=ms[i];g[i]=0;for(int j=0;j<K;j++)d[i][j]=0,W[i][j]=F[i][j]=1;}maxS=maxSD=0;sdi=sdK=-1;lam=200;rule=1;wasted=0;}
 db FF(int i,int j)const{return W[i][j]>1e-5?F[i][j]:0;}
 void Tm(db T[KM][KM],bool typ=false)const{for(int i=0;i<K;i++)for(int j=0;j<K;j++){db s=0;for(int k=0;k<K;k++)s+=m[k]*d[i][k]*(typ?W[k][j]:FF(k,j));T[i][j]=s;}} // T[i][j]=T_i(j)
 db level(int i)const{db s=0;for(int k=0;k<K;k++)s+=m[k]*d[i][k];return s;}
 // star danger of type i on the prefix sets K of types ordered by S_ik: (mass of K open to i)/(claims Breaker gets inside K before S=1)
 db SD(int i,const db T[KM][KM],db*out,int&cnt,int*sets=0,db*dif=0,int*ord=0,int oc=-1)const{int o[KM],c=0;db S[KM];for(int k=0;k<K;k++)S[k]=T[i][k]+T[k][i];if(oc>=0){c=oc;copy(ord,ord+c,o);}else{for(int k=0;k<K;k++)if(W[i][k]>1e-5)o[c++]=k;
  stable_sort(o,o+c,[&](int a,int b){return S[a]>S[b]+1e-9;});if(ord)copy(o,o+c,ord);}db A=0,sS=0,FKK=0,TK=0,best=0;int mask=0;cnt=0;
  for(int x=0;x<c;x++){int k=o[x];db a=max(m[k]*W[i][k],1e-12);
   for(int y=0;y<x;y++){int l=o[y];db al=m[l]*W[i][l];FKK+=2*a*al*FF(k,l);TK+=al*m[k]*d[l][k]*FF(k,i)+a*m[l]*d[k][l]*FF(l,i);}
   FKK+=a*a*FF(k,k);TK+=a*m[k]*d[k][k]*FF(k,i);A+=a;sS+=a*S[k];mask|=1<<k;
   db Sb=sS/A,Fb=max(FKK/(A*A),1e-3),t=TK/A;db C=Sb>=1?1e-9:beta*((1-Sb)*(1-Sb)/2+t*(1-Sb))/Fb;db r=min((A+kap)/(C+kap),3.);if(sets)sets[cnt]=mask;if(dif)dif[cnt]=A-C;out[cnt++]=r;best=max(best,r);}
  return best;}
 // total count (Glazik-Srivastav with hedged degree M): U_i / ((beta'/2)(1-M_i)^2), beta' half way between 2 and beta
 db Mh(int i)const{db s=0;for(int k=0;k<K;k++)if(d[i][k]>0){db f=0;for(int b=0;b<K;b++)f+=m[b]*FF(k,b);s+=m[k]*d[i][k]*f;}return s;}
 db SDa(int i,const db T[KM][KM])const{db u=0,M=0;for(int k=0;k<K;k++){u+=m[k]*W[i][k];if(W[i][k]>1e-4)M=max(M,T[i][k]);}if(u<1e-9)return 0;M=min(M,.999);return min((u+kap)/((.5+beta/4)*(1-M)*(1-M)+kap),3.);}
 int useA=1;bool stopSD=true; // stopSD: end the play once SD>2.9
 bool allsets=false;
 // all subsets of open types: calls f(mask,ratio)
 template<class Fn>void SDall(int i,const db T[KM][KM],Fn f)const{int o[KM],c=0;for(int k=0;k<K;k++)if(W[i][k]>1e-5)o[c++]=k;db a[KM],S[KM],q[KM][KM],t[KM][KM];for(int x=0;x<c;x++){a[x]=m[o[x]]*W[i][o[x]];S[x]=T[i][o[x]]+T[o[x]][i];}
  for(int x=0;x<c;x++)for(int y=0;y<c;y++){q[x][y]=a[x]*a[y]*FF(o[x],o[y]);t[x][y]=a[x]*m[o[y]]*d[o[x]][o[y]]*FF(o[y],i);}
  for(int z=1;z<1<<c;z++){db A=0,sS=0,Q=0,TK=0;int mk=0;for(int x=0;x<c;x++)if(z>>x&1){A+=a[x];sS+=a[x]*S[x];mk|=1<<o[x];for(int y=0;y<c;y++)if(z>>y&1)Q+=q[x][y],TK+=t[x][y];}
   db Sb=sS/A,Fb=max(Q/(A*A),1e-3),tt=TK/A;db C=Sb>=1?1e-9:beta*((1-Sb)*(1-Sb)/2+tt*(1-Sb))/Fb;f(mk,min((A+kap)/(C+kap),3.));}}
 struct Ord{int o[KM][KM],c[KM];};
 db Phi(Ord&O,bool fix)const{db T[KM][KM];Tm(T);db o[KM];int c;db M=-1e300,s=0;auto add=[&](db e){if(e>M){s=s*exp(M-e)+1;M=e;}else s+=exp(e-M);}; // log-sum-exp without overflow
  for(int i=0;i<K;i++){if(allsets){SDall(i,T,[&](int,db r){add(lam*(min(r,2.9)-1));});if(useA)add(lam*(SDa(i,T)-1));continue;}if(fix)SD(i,T,o,c,0,0,O.o[i],O.c[i]);else{SD(i,T,o,c,0,0,O.o[i]);O.c[i]=c;}for(int x=0;x<c;x++)add(lam*(min(o[x],2.9)-1));if(useA)add(lam*(SDa(i,T)-1));}return (M+log(s))/lam;}
 void stat(){db T[KM][KM];Tm(T);db o[KM];int c,se[KM];for(int i=0;i<K;i++){SD(i,T,o,c,se);for(int x=0;x<c;x++)if(o[x]>maxSD){maxSD=o[x];sdi=i;sdK=se[x];}}}
 // claim amount c (units n^2) on the group pair (x,y), uniform over its open pairs; returns what could be placed
 db openmass(int x,int y)const{db s=0;for(int a=0;a<K;a++)if(g[a]==x)for(int b=0;b<K;b++)if(g[b]==y)s+=m[a]*m[b]*W[a][b];return x==y?s/2:s;}
 void scale(int x,int y,db f){for(int a=0;a<K;a++)for(int b=0;b<K;b++)if((g[a]==x&&g[b]==y)||(g[a]==y&&g[b]==x)){W[a][b]*=f;F[a][b]*=f;if(W[a][b]<1e-5)W[a][b]=0;}}
 vector<array<db,3>>*lg=0;db claim(int x,int y,db c){db o=openmass(x,y);if(o<=1e-13)return 0;db u=min(c,o);if(lg)lg->push_back({(db)x,(db)y,u});scale(x,y,1-u/o);return u;}
 void regroup(int A,int B){map<array<int,3>,int>M;int ng[KM];for(int i=0;i<K;i++){array<int,3>k={g[i],(A>>i)&1,(B>>i)&1};auto it=M.find(k);if(it==M.end())it=M.emplace(k,(int)M.size()).first;ng[i]=it->second;}for(int i=0;i<K;i++)g[i]=ng[i];}
 int ngroups()const{int r=0;for(int i=0;i<K;i++)r=max(r,g[i]+1);return r;}
 void freeclaims(int ga,int gb,db c){ // ga,gb groups just played
  int G=ngroups();
  if(rule==0){c-=claim(ga,gb,c);wasted+=c;return;}                          // local rule
  if(rule==2){ // uniform at the two ends, half each
   for(int z:{ga,gb}){db tot=0;for(int y=0;y<G;y++)tot+=openmass(z,y)*(z==y?2:1);if(tot<=0)continue;for(int y=0;y<G;y++){db o=openmass(z,y)*(z==y?2:1);claim(z,y,c/2*o/tot);}}return;}
  int ch=chunks;db left=c;{db T[KM][KM];Tm(T);bool dn[KM][KM]={};for(int a=0;a<K;a++)for(int b=a;b<K;b++)if(W[a][b]>1e-5&&T[a][b]+T[b][a]>clean&&!dn[g[a]][g[b]]){dn[g[a]][g[b]]=dn[g[b]][g[a]]=1;db u=claim(g[a],g[b],left);left-=u;cleaned+=u;}}c=max(left,1e-15);for(int it=0;it<2*ch+4&&left>1e-14;it++){db piece=min(left,c/ch);Ord O;db P0=Phi(O,false),bv=1e18;int bx=-1,by=-1;
   for(int x=0;x<G;x++)for(int y=x;y<G;y++){db o=openmass(x,y);if(o<=1e-12)continue;db u=min(piece,o)*1e-3;St s=*this;s.scale(x,y,1-u/o);db v=(s.Phi(O,true)-P0)/u;if(v<bv){bv=v;bx=x;by=y;}}
   if(bx<0)break;left-=claim(bx,by,piece);}
  wasted+=left;}
 bool play(int A,int B,db amt,db h){ // returns false if stuck
  regroup(A,B);db mB=0;for(int b=0;b<K;b++)if(B>>b&1)mB+=m[b];db mA=0;for(int a=0;a<K;a++)if(A>>a&1)mA+=m[a];amt=min(amt,1.2*mB/max(mA,mB));int nn=max(1,(int)ceil(amt*max(1.,max(mA,.5)/mB)/h-1e-9));db dl=amt/nn;int ga=-1,gb=-1;for(int i=0;i<K;i++){if(A>>i&1&&ga<0)ga=g[i];if(B>>i&1&&gb<0)gb=g[i];}
  for(int t=0;t<nn;t++){db mo=0;for(int b=0;b<K;b++)if(B>>b&1)for(int a=0;a<K;a++)if(A>>a&1&&W[a][b]>1e-4){mo+=1;break;}if(mo==0)return false;
   db dd=dl/mB;db T[KM][KM];Tm(T);db H[KM][KM]={},fr=0;map<pair<int,int>,db>PF;db D[KM][KM]={};
   for(int a=0;a<K;a++)if(A>>a&1)for(int b=0;b<K;b++)if(B>>b&1&&W[a][b]>1e-4){if(D[a][b]>0)continue;D[a][b]=D[b][a]=dd;db S=T[a][b]+T[b][a];maxS=max(maxS,S);db th=S>1?1/S:1;
     for(int k=0;k<K;k++){db u=beta*th*m[a]*d[a][k]*FF(k,b)*dd;H[b][k]+=u;H[k][b]+=u;if(a!=b){u=beta*th*m[b]*d[b][k]*FF(k,a)*dd;H[a][k]+=u;H[k][a]+=u;}}
     {db f=beta*(1-th*S)*dd*m[a]*m[b]*(a==b?.5:1);fr+=f;PF[{g[a],g[b]}]+=f;}}
   for(int a=0;a<K;a++)for(int b=0;b<K;b++){d[a][b]+=D[a][b];W[a][b]=max(0.,W[a][b]-H[a][b]);}
   if(rule==1)freeclaims(ga,gb,fr);else for(auto&z:PF)freeclaims(z.first.first,z.first.second,z.second);stat();
   if(hook)hook(*this);if(stopSD&&maxSD>2.9)return true;}
  return true;}
};
