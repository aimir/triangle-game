// Slack rule for model P (rho0=0) or P0 (rho0=1): in every small step Breaker spends the free claims so that Phi = sum_u m_u exp(lam*v_u) falls most per claim.
// v_u = value of a tiny star from a clone of u: min over centre policies of max over leaf orders of the largest S met at an open pair (if S passes 1: 1 + open mass left). Only a few policies and orders, so v_u is neither an upper nor a lower bound of the true value in general.
#pragma once
#include <bits/stdc++.h>
using namespace std;typedef double db;const int KM=16;
struct Seq{int a,b;db amt;};
struct St{int K;db beta,m[KM],d[KM][KM],F[KM][KM],C[KM][KM];bool p0=false;db lam=150;db h=.01;
 void init(int k,db b,const db*ms){K=k;beta=b;for(int i=0;i<K;i++){m[i]=ms[i];for(int j=0;j<K;j++)d[i][j]=C[i][j]=0,F[i][j]=1;}}
 db rho(int i,int j)const{return p0?1.:max(0.,1-beta*C[i][j]);}
 db fb(int i,int j)const{return rho(i,j)>1e-9?F[i][j]:0;}
 db T(int i,int j)const{db s=0;for(int k=0;k<K;k++)s+=m[k]*d[i][k]*fb(k,j);return s;}
 db S(int i,int j)const{return T(i,j)+T(j,i);}
 bool pc=false; // L^c type winning condition: S counts F also where rho=0, capped by the mass with rho>0 (one colour); budget as in P
 db Tc(int i,int j)const{db s=0,c=0;for(int k=0;k<K;k++){s+=m[k]*d[i][k]*F[k][j];if(rho(k,j)>1e-9)c+=m[k]*d[i][k];}return min(s,c);}
 db Sw(int i,int j)const{return pc?Tc(i,j)+Tc(j,i):S(i,j);}
 int npol()const{return 6+K*K;}
 db Rm[KM][KM];void mR(){for(int i=0;i<K;i++)for(int j=0;j<K;j++)Rm[i][j]=rho(i,j);}
 db lev(int i)const{db s=0;for(int k=0;k<K;k++)s+=m[k]*d[i][k];return s;}
 db U(int i)const{db s=0;for(int k=0;k<K;k++)s+=m[k]*F[i][k]*rho(i,k);return s;}
 // star from a clone of u with leaf order q and centre policy p
 // danger = -(slack in mass units): S stays below v<1 -> -(beta/2)(1-v)^2 ; S passes 1 with open mass o -> +o
 db star(int u,Seq q,int p,const db (*G)[KM])const{db v=star0(u,q,p,G);return v<=1?-beta/2*(1-v)*(1-v):v-1;}
 db star0(int u,Seq q,int p,const db (*G)[KM])const{ // G = Fbar matrix, G[u][.] start shares
  db f[KM],R[KM],XF[KM],Tk[KM],XC[KM],XM[KM],TC[KM],TM[KM];bool op[KM];int c1=-1,c2=-1;if(p>=6){c1=(p-6)/K;c2=(p-6)%K;p=6;}int nop=0;db val=0,gained=0;
  for(int k=0;k<K;k++){f[k]=G[u][k];R[k]=rho(u,k);op[k]=f[k]>1e-9&&R[k]>1e-9;if(!op[k])f[k]=0;nop+=op[k];}
  for(int k=0;k<K;k++){XF[k]=Tk[k]=0;for(int l=0;l<K;l++)XF[k]+=m[l]*d[u][l]*G[l][k],Tk[k]+=m[l]*d[k][l]*f[l];}
  auto raw=[&](int l,int k){return Rm[l][k]>1e-9?G[l][k]:F[l][k];};
  if(pc)for(int k=0;k<K;k++){XC[k]=XM[k]=TC[k]=TM[k]=0;for(int l=0;l<K;l++){XC[k]+=m[l]*d[u][l]*raw(l,k);if(Rm[l][k]>1e-9)XM[k]+=m[l]*d[u][l];TC[k]+=m[l]*d[k][l]*(op[l]?f[l]:Rm[u][l]>1e-9?G[u][l]:F[u][l]);if(R[l]>1e-9)TM[k]+=m[l]*d[k][l];}}
  auto Sx=[&](int k){return pc?max(XF[k]+Tk[k],min(XC[k],XM[k])+min(TC[k],TM[k])):XF[k]+Tk[k];};
  auto drop=[&](int l,db nf,bool force=false){db df=f[l]-nf;if(pc){if(!force)for(int k=0;k<K;k++)TC[k]-=m[l]*d[k][l]*df;else for(int k=0;k<K;k++)TM[k]-=m[l]*d[k][l];}f[l]=nf;for(int k=0;k<K;k++)Tk[k]-=m[l]*d[k][l]*df;if(nf<=1e-9){if(op[l]){op[l]=false;nop--;}}};
  int ph=0;for(int it=0;it<400&&nop;it++){int ks=-1;db sm=-1;for(int k=0;k<K;k++)if(op[k]){db s=Sx(k);if(s>sm)sm=s,ks=k;}
   val=max(val,sm);if(sm>1){db o=0;for(int k=0;k<K;k++)o+=m[k]*R[k]*f[k];return 1+o;}
   int k;if(ph==0&&(!op[q.a]||gained>=q.amt))ph=1;if(ph==1&&!op[q.b])ph=2;k=ph==0?q.a:ph==1?q.b:ks;
   db dt=h,s=min(1.,XF[k]+Tk[k]+.5*dt*G[k][k]);db B=beta*(1-s)*dt;db B0=B,s0=Sx(k);
   gained+=dt;for(int j=0;j<K;j++)XF[j]+=dt*G[k][j];if(pc)for(int j=0;j<K;j++){XC[j]+=dt*raw(k,j);if(Rm[k][j]>1e-9)XM[j]+=dt;}
   if(!p0)for(int l=0;l<K;l++)if(op[l]&&d[k][l]>0){R[l]-=beta*d[k][l]*dt;if(R[l]<=1e-9){R[l]=0;drop(l,0,true);}}
   // cheap targets first
   for(int l=0;l<K&&B>0;l++)if(op[l]&&Sx(l)>.5){db c=m[l]*R[l]*f[l];if(c<.3*B){B-=c;drop(l,0);}}
   for(int g=0;g<4&&B>1e-15&&nop;g++){int l=-1;
    if(p==0)l=op[k]?k:-1;else if(p==2){db b=0;int w=-1;db bs=-1;for(int j=0;j<K;j++)if(op[j]&&Sx(j)>bs)bs=Sx(j),w=j;for(int j=0;j<K;j++)if(op[j]&&d[w][j]/R[j]>b)b=d[w][j]/R[j],l=j;}
    else if(p==3){db b=-1;for(int j=0;j<K;j++)if(op[j]&&Sx(j)>b)b=Sx(j),l=j;}
    else if(p==4){db b=1e-6;for(int j=0;j<K;j++)if(op[j]&&Tk[j]>b)b=Tk[j],l=j;}
    else if(p==5){db b=-1;for(int j=0;j<K;j++)if(op[j]){db lv=0;for(int i=0;i<K;i++)lv+=m[i]*d[j][i];if(lv>b)b=lv,l=j;}}
    if(p==6)l=op[c1]?c1:op[c2]?c2:-1;
    if(p==1||l<0){ // level the largest shares
     db mx=0,nx=0,pr=0;for(int j=0;j<K;j++)if(op[j])mx=max(mx,f[j]);for(int j=0;j<K;j++)if(op[j]){if(f[j]>=mx-1e-9)pr+=m[j]*R[j];else nx=max(nx,f[j]);}
     db dn=min(mx-nx,B/pr);for(int j=0;j<K;j++)if(op[j]&&f[j]>=mx-1e-9)drop(j,max(0.,mx-dn));B-=dn*pr;continue;}
    db c=m[l]*R[l],a=min(B,c*f[l]);drop(l,a>=c*f[l]*(1-1e-12)?0.:f[l]-a/c);B-=a;}
   if(!op[k]||!nop)val=max(val,min(1.,s0+(1-B/max(B0,1e-300))*dt*G[k][k]));
  }return val;}
 struct Val{db v; // danger, see star()
  int p;vector<pair<db,int>>top;};
 vector<Seq> seqs;void mk(){seqs.clear();for(int a=0;a<K;a++){if(m[a]<1e-3)continue;for(int b=0;b<K;b++){if(m[b]<1e-3)continue;if(a==b)seqs.push_back({a,b,9});else{seqs.push_back({a,b,.12});seqs.push_back({a,b,.35});seqs.push_back({a,b,9});}}}}
 void Gm(db G[KM][KM]){mR();for(int i=0;i<K;i++)for(int j=0;j<K;j++)G[i][j]=fb(i,j);}
 int lp[KM]={},ls[KM]={};
 Val value(int u,const db(*G)[KM]){Val b;b.v=1e9;b.p=0;int NQ=npol();for(int pp=-1;pp<NQ;pp++){int p=pp<0?lp[u]:pp;if(pp>=0&&pp==lp[u])continue;db mx=-9;vector<pair<db,int>>t;for(int ss=-1;ss<(int)seqs.size();ss++){int s=ss<0?ls[u]:ss;if(ss>=0&&ss==ls[u])continue;db v=star(u,seqs[s],p,G);t.push_back({v,s});mx=max(mx,v);if(mx>=b.v){ls[u]=s;break;}}if(mx<b.v){b.v=mx;b.p=p;sort(t.rbegin(),t.rend());vector<pair<db,int>>o;int ca[KM]={};for(auto&z:t)if(z.first>mx-.01&&o.size()<10&&ca[seqs[z.second].a]<2)o.push_back(z),ca[seqs[z.second].a]++;b.top=o;}}lp[u]=b.p;if(!b.top.empty())ls[u]=b.top[0].second;return b;}
 vector<Val> vals(){db G[KM][KM];Gm(G);vector<Val>r;for(int u=0;u<K;u++)r.push_back(value(u,G));return r;}
 bool full=true; // full evaluation of the star values in every step
 db pi=0; // share of the claims of a play that is spent on the played pair first
 db maxS=0;int wi=0,wj=0;db spent=0;
 // one step: pairs L, density dd; vs = star values from the last full evaluation (policies and worst orders are reused)
 bool step(const vector<pair<int,int>>&L,db dd,vector<Val>&vs,int portions=4){db pool=0;db nd[KM][KM]={};bool any=false;vector<array<db,3>>pb;
  for(auto&pr:L){int i=pr.first,j=pr.second;if(fb(i,j)<=0)continue;any=true;db sw=Sw(i,j);if(sw>maxS)maxS=sw,wi=i,wj=j;db s=S(i,j);s+=.5*dd*(m[j]*fb(j,j)+m[i]*fb(i,i));db b0=beta*max(0.,1-s)*m[i]*m[j]*dd*(i==j?.5:1);pool+=b0;pb.push_back({i,j,pi*b0});nd[i][j]=nd[j][i]=dd;}
  if(!any)return false;
  for(int i=0;i<K;i++)for(int j=0;j<K;j++)d[i][j]+=nd[i][j];for(int i=0;i<K;i++)for(int j=0;j<K;j++){db s=0;for(int k=0;k<K;k++)s+=m[k]*d[i][k]*d[k][j];C[i][j]=s;}
  if(pi>0)for(auto&z:pb){int i=(int)z[0],j=(int)z[1];db r=rho(i,j);if(r<=1e-9||F[i][j]<=0)continue;db c=m[i]*m[j]*r*(i==j?.5:1),a=min(z[2],c*F[i][j]);db nf=F[i][j]-a/c;if(nf<1e-7)nf=0;F[i][j]=F[j][i]=nf;pool-=a;spent+=a;}
  db G[KM][KM];for(int g=0;g<portions&&pool>0;g++){db B=pool/(portions-g);Gm(G);if(g==0&&full)for(int u=0;u<K;u++)vs[u]=value(u,G);db w[KM],dm[KM],base[KM][10];for(int u=0;u<K;u++){db mx=-9;for(size_t q=0;q<vs[u].top.size();q++){base[u][q]=star(u,seqs[vs[u].top[q].second],vs[u].p,G);mx=max(mx,base[u][q]);}w[u]=m[u]*exp(lam*mx);dm[u]=mx;}db D0=-9;for(int u=0;u<K;u++)D0=max(D0,dm[u]);for(int u=0;u<K;u++)w[u]=m[u]*exp(lam*(dm[u]-D0));
   db wm=0;for(int u=0;u<K;u++)wm=max(wm,w[u]);if(wm>0)for(int u=0;u<K;u++)w[u]/=wm;
   int bi=-1,bj=-1;db bg=-1;for(int i=0;i<K;i++)for(int j=i;j<K;j++)if(G[i][j]>0){db c=m[i]*m[j]*rho(i,j)*(i==j?.5:1);db e=min(G[i][j],max(.005,min(1.,B/c)));db o=G[i][j];G[i][j]=G[j][i]=o-e;db gain=0;for(int u=0;u<K;u++){db z=0,zw=0;for(size_t q=0;q<vs[u].top.size();q++){db y=exp(lam*(base[u][q]-dm[u]));zw+=y;z+=y*(base[u][q]-star(u,seqs[vs[u].top[q].second],vs[u].p,G));}if(zw>0)gain+=w[u]*z/zw;}
     G[i][j]=G[j][i]=o;gain=gain/(c*e)+1e-9*(1+(nd[i][j]>0));if(gain>bg)bg=gain,bi=i,bj=j;}
   if(bi<0)break;db c=m[bi]*m[bj]*rho(bi,bj)*(bi==bj?.5:1),a=min(B,c*F[bi][bj]);db nf=F[bi][bj]-a/c;if(nf<1e-7)nf=0;F[bi][bj]=F[bj][bi]=nf;pool-=a;spent+=a;}
  return true;}
};
