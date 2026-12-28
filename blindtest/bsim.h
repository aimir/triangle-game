// Group model of the Maker-Breaker triangle game, rules that see only D and H (not the groups).
// Written from the definitions in pairrule/pair.tex Section 1; compared with pairrule/blind.cpp (see NOTES.md).
#pragma once
#include <bits/stdc++.h>
using namespace std;typedef double db;
#ifndef REAL
#define REAL double
#endif
struct Play{int A,B;db q;};                       // q = rise of D on every open pair of A x B
struct Plan{int K;vector<db>m;vector<Play>p;};
struct Par{db be=2.05,eta=.002,h=.05,thr=1e-3,gam=0,fmax=4,th=0,tau=.3;int rule=100,pw=30;}; // th: potential weight (m_a m_b)^(1-th), only a shift eta*th*log(1/m): th=1 removes most of the lag for small groups; gam: direct term (closing a dangerous pair itself), rule 0 = pair rule
struct Res{db S=0;       // largest S at an open pair (H>thr), any time
           db viol=-9;   // largest W-1+beta h(S) at an open pair with S>=s0, any time
           db dual=-9;   // largest S at an open pair with both halves >= sm
           db mh=0;     // largest smaller half at an open pair
           db vall=-9;  // largest viol at any pair, open or closed, any S
           db dviol=-9;  // largest viol at an open pair with both halves >= sm
           long steps=0;int pi=0,pj=0,pt=-1;
           bool bad=false;}; // a non finite number appeared: the result is worthless (bit test, because of -ffast-math)
static inline bool nonfin(db y){uint64_t b;memcpy(&b,&y,8);return ((b>>52)&2047)==2047;}
static inline db powi(db x,int n){db r=1;while(n){if(n&1)r*=x;x*=x;n>>=1;}return r;}
static inline double fexp(double x){return exp(x);}
static inline float fexp(float x){ // exp for x in [-86,20], relative error about 2e-7, exact at 0; written so that loops vectorise
 x*=1.44269504088896f;float fi=__builtin_rintf(x),g=x-fi;float q=1+g*(.69314718f+g*(.24022651f+g*(.05550411f+g*(.00961813f+g*(.00133336f+g*(.00015404f+g*.00001525f))))));
 int32_t e=((int32_t)fi+127)<<23;float s;memcpy(&s,&e,4);return q*s;}
static long gBadN=0;
template<int N,class R=db>struct Sim{
#define FJ for(int j=0;j<N;j++)
 typedef R VV __attribute__((vector_size(N*sizeof(R)),may_alias));static VV&v(R*x){return *(VV*)x;}
 alignas(64) R D[N][N],H[N][N],C0[N][N],W[N][N],S[N][N],E[N][N],V[N][N],f[N][N],c[N][N],HM[N][N],DM[N][N],P[N][N],X[N][N],m[N],on[N],pad[N],lm[N];bool wantdual=false;int PA=-1,PB=-1; // PA,PB: look only at this pair for dual/dviol

 int K;Par p;db s0=.5,sm=.05;db T,Zt,vm;Res r;
 void (*alloc)(Sim&)=nullptr; // optional replacement for the free-claim rule: must fill V (weights, sum V m m = Zt)
 int curplay=0;db curfrac=0;
 void init(const Plan&P0,const Par&p0){K=P0.K;p=p0;for(int i=0;i<N;i++){m[i]=i<K?P0.m[i]:0;on[i]=i<K;lm[i]=i<K?-p0.th*p0.eta*log(P0.m[i]):0;pad[i]=i<K?0:9;for(int j=0;j<N;j++){D[i][j]=0;H[i][j]=(i<K&&j<K)?1:0;}}r=Res();}
 void WS(){ // W_ij = <H_i,H_j>, S_ij = <D_i,H_j>+<D_j,H_i>
  for(int i=0;i<K;i++)v(HM[i])=v(H[i])*v(m),v(DM[i])=v(D[i])*v(m);
  for(int i=0;i<K;i++){VV w=v(H[0])*HM[i][0],s=v(H[0])*DM[i][0],s2=v(D[0])*HM[i][0];for(int k=1;k<K;k++){const R h=HM[i][k],d=DM[i][k];const VV hk=v(H[k]);w+=hk*h;s+=hk*d;s2+=v(D[k])*h;}v(W[i])=w;v(S[i])=s+s2;}
 }
 void greedy(){ // weights V ~ (fall of the potential per claim)^pw * H
  const R be=p.be,ie=1/p.eta,gam=p.gam,thr=p.thr;alignas(64) R vi[N][N];R vmx=-1e9;
  for(int i=0;i<K;i++){R t=-1e9;FJ{R s=min(S[i][j],(R)1);vi[i][j]=W[i][j]-1+be*(s-s*s/2)+lm[i]+lm[j]-pad[j];t=max(t,vi[i][j]);}vmx=max(vmx,t);}
  vm=vmx;
  for(int i=0;i<K;i++)FJ{E[i][j]=fexp(max((R)-80,(vi[i][j]-vmx)*ie))*on[j];X[i][j]=be*max((R)0,1-S[i][j])*E[i][j];}
  R Vm=0;for(int u=0;u<K;u++){alignas(64) R t[N];VV t1=v(H[0])*(E[u][0]*m[0]),t2=v(D[0])*(X[u][0]*m[0]),t3=v(E[0])*HM[u][0],t4=v(X[0])*DM[u][0];for(int b=1;b<K;b++){t1+=v(H[b])*(E[u][b]*m[b]);t2+=v(D[b])*(X[u][b]*m[b]);t3+=v(E[b])*HM[u][b];t4+=v(X[b])*DM[u][b];}v(t)=t1+t2+t3+t4;
   R q=0;FJ{t[j]+=gam*E[u][j];V[u][j]=t[j];q=max(q,H[u][j]>thr?t[j]:(R)0);}Vm=max(Vm,q);}
  if(Vm<=0)Vm=1;R z=0;const R iV=1/Vm;const int pw=p.pw;
  for(int u=0;u<K;u++){alignas(64) R x[N];
#ifndef NOCAP
   FJ x[j]=min(V[u][j]*iV,(R)1);
#else
   FJ x[j]=V[u][j]*iV;
#endif
    // the cap matters only for pairs with H<=thr, which Vm ignores: without it x^pw overflows

   if(pw==30)FJ{R a=x[j],x2=a*a,x4=x2*x2,x8=x4*x4;x[j]=x8*x8*x8*x4*x2;}else FJ x[j]=x[j]>0?exp((R)pw*log(x[j])):(R)0;
   R t=0;FJ{x[j]=H[u][j]>(R)1e-9?x[j]*H[u][j]:(R)0;V[u][j]=x[j];t+=x[j]*m[j];}z+=t*m[u];}
  Zt=z/2; // sum over unordered pairs, the diagonal counts one half
 }
 // local rules (controls): free claims after a play a-b go to (a,k) with k like b, or to (b,k) with k like a; the row with the larger star deficit first
 // rule 1 all k alike, 2 exp(-|D_k-D_b|^2/tau^2), 3 two-step walk tau+(D^2)_kb
 void local(const vector<pair<int,int>>&pr){const db be=p.be;static thread_local db rho[N][N],df[N],cc[N][N];
  for(int i=0;i<K;i++){db x=0,w=0;for(int k=0;k<K;k++)x+=DM[i][k],w+=HM[i][k];df[i]=w-1+be*(x-x*x/2);for(int j=0;j<K;j++)cc[i][j]=0;}
  for(int i=0;i<K;i++)for(int j=0;j<K;j++){db u=0;if(p.rule==1)u=1;else if(p.rule==2){for(int k=0;k<K;k++){db d=D[i][k]-D[j][k];u+=m[k]*d*d;}u=exp(-u/(p.tau*p.tau));}else{for(int k=0;k<K;k++)u+=m[k]*D[i][k]*D[j][k];u+=p.tau;}rho[i][j]=u;}
  for(auto&[a,b]:pr){db M=be*max((R)0,(R)1-S[a][b])*(a==b?.5:1),lam=1/(1+exp(-(df[a]-df[b])/p.eta));for(int e=0;e<2;e++){int u=e?b:a,w=e?a:b;db L=e?1-lam:lam,Z=0;for(int k=0;k<K;k++)Z+=HM[u][k]*rho[k][w];if(Z<1e-12)continue;
    for(int k=0;k<K;k++){db x=L*M*m[w]*H[u][k]*rho[k][w]/Z;if(k==u)cc[u][u]+=2*x;else cc[u][k]+=x,cc[k][u]+=x;}}}
  for(int i=0;i<K;i++)for(int j=0;j<K;j++)c[i][j]=cc[i][j];}
 void note(){ // record danger at open pairs
  const R thr=p.thr,be=p.be,q0=s0;R bs=0,bv=-9;for(int i=0;i<K;i++){R a=0,b=-9;FJ{R s=H[i][j]>thr?S[i][j]:(R)0,t=min(s,(R)1);a=max(a,s);b=max(b,s>=q0?W[i][j]-1+be*(t-t*t/2):(R)-9);}bs=max(bs,a);bv=max(bv,b);}
  if(bs>r.S){r.S=bs;r.pt=curplay;for(int i=0;i<K;i++)for(int j=i;j<K;j++)if(H[i][j]>thr&&S[i][j]>=bs)r.pi=i,r.pj=j;}
  if(bv>r.viol)r.viol=bv;
  {R q=-9;for(int i=0;i<K;i++){R b=-9;FJ{R t=min(S[i][j],(R)1);b=max(b,W[i][j]-1+be*(t-t*t/2)-pad[j]);}q=max(q,b);}if(q>r.vall)r.vall=q;}
  if(wantdual&&sm<0&&PA>=0){R t=min(S[PA][PB],(R)1),vv=W[PA][PB]-1+be*(t-t*t/2);if(H[PA][PB]>thr){r.mh=max(r.mh,(db)min(t,(R)-sm));if(t>=(R)-sm)r.dviol=max(r.dviol,(db)vv),r.dual=max(r.dual,(db)S[PA][PB]);}} // sm<0: named pair, S>=-sm, halves ignored
  else if(wantdual)for(int i=0;i<K;i++)for(int j=i+1;j<K;j++)if(H[i][j]>thr&&S[i][j]>=2*min((R)sm,(R)r.mh)&&(PA<0||(i==PA&&j==PB))){R t=min(S[i][j],(R)1),vv=W[i][j]-1+be*(t-t*t/2);if(vv<=r.dviol&&S[i][j]<=r.dual&&r.mh>=(R)sm)continue;R a=0;for(int k=0;k<K;k++)a+=DM[i][k]*H[k][j];r.mh=max(r.mh,(db)min(a,S[i][j]-a));if(min(a,S[i][j]-a)>=(R)sm){r.dual=max(r.dual,(db)S[i][j]);r.dviol=max(r.dviol,(db)vv);}}
 }
 db rates(const vector<pair<int,int>>&pr,bool rec){ // f forced (exponent) rates, c free closing rates; returns largest rate
  WS();if(rec)note();const R be=p.be;
  memset(P,0,sizeof P);T=0;for(auto&[a,b]:pr){P[a][b]=P[b][a]=1;T+=be*max((R)0,(R)1-S[a][b])*m[a]*m[b]*(a==b?.5:1);}
  for(int i=0;i<K;i++){VV t=v(D[0])*(P[i][0]*m[0]),t2=v(P[0])*DM[i][0];for(int a=1;a<K;a++){t+=v(D[a])*(P[i][a]*m[a]);t2+=v(P[a])*DM[i][a];}v(f[i])=(t+t2)*be;}
  if(p.rule==0){memset(c,0,sizeof c);for(auto&[a,b]:pr)c[a][b]=c[b][a]=be*max((R)0,(R)1-S[a][b]);}
  else if(p.rule<10)local(pr);
  else{if(alloc)alloc(*this);else greedy();const R z=Zt>1e-30?T/Zt:0;for(int i=0;i<K;i++)FJ c[i][j]=z*V[i][j];}
  R mx=1e-9;const R h4=p.h/.4,t2=2*p.thr;const bool r0=p.rule==0;for(int i=0;i<K;i++){R t=0;if(r0)FJ t=max(t,f[i][j]+c[i][j]);else FJ{R q=H[i][j]>t2?max(max(c[i][j],f[i][j]),h4*c[i][j]/max(H[i][j],(R)1e-9)):(R)0;t=max(t,q);}mx=max(mx,t);}
  return mx;}
 void apply(const vector<pair<int,int>>&pr,db dd0){const R dd=dd0;for(auto&[a,b]:pr){D[a][b]+=dd;if(a!=b)D[b][a]+=dd;} // spends exactly T*dd unless a pair is used up in this step
  for(int i=0;i<K;i++)FJ H[i][j]=max((R)0,H[i][j]*fexp(-min((R)80,f[i][j]*dd))-c[i][j]*dd);
  for(int i=0;i<K;i++)for(int j=0;j<i;j++)H[i][j]=H[j][i];} // needed: rounding makes H unsymmetric and this error grows fast
 // stop!=0: called after every step; returns true to abort
 Res run(const Plan&P0,const Par&p0,db abortS=1e9,function<void(Sim&,int)>cb=nullptr){init(P0,p0);
  int t=0;for(auto&q:P0.p){curplay=t++;vector<pair<int,int>>pr;for(int i=0;i<K;i++)for(int j=i;j<K;j++)if((((q.A>>i&1)&&(q.B>>j&1))||((q.A>>j&1)&&(q.B>>i&1)))&&H[i][j]>p.thr)pr.push_back({i,j});
   db left=q.q,fac=1,T0=0;long it=0;while(left>1e-12*q.q&&!pr.empty()&&it++<20000000){curfrac=1-left/q.q;
    db rm=rates(pr,true);if(r.S>abortS)return r;db mm=0;for(auto&[a,b]:pr)mm=max(mm,(db)max(m[a],m[b]));rm=max(rm,p.be*mm);if(nonfin(rm)||nonfin(T)||nonfin(Zt)){r.bad=true;gBadN++;return r;}db dd=min(left,p.h/rm);if(p.rule)dd=min(dd,fac*p.h/.05*p.eta/(p.be*mm));
    if(p.rule){if(T0>0&&T>0){R tv=0;const R i1=1/T,i0=1/T0;for(int i=0;i<K;i++){R t=0;FJ t+=fabs(c[i][j]*i1-C0[i][j]*i0)*m[j];tv+=t*m[i]/2;}if(tv<.04)fac=min(p.fmax,fac*1.4);else if(tv>.12)fac=max(1.,fac/2);}memcpy(C0,c,sizeof c);T0=T;} // step grows while the allocation of claims is steady
    apply(pr,dd);r.steps++;
    left-=dd;size_t n=0;for(auto&x:pr)if(H[x.first][x.second]>p.thr)pr[n++]=x;pr.resize(n);}
   WS();note();if(cb)cb(*this,curplay);if(r.S>abortS)return r;}
  return r;}
};
static int gPA=-1,gPB=-1;
static inline Res simulate(const Plan&P,const Par&p,db abortS=1e9,db s0=.5,db sm=.05,bool dual=false){
 if(P.K<=8){static thread_local Sim<8,REAL> s;s.s0=s0;s.sm=sm;s.wantdual=dual;s.PA=gPA;s.PB=gPB;return s.run(P,p,abortS);}
 if(P.K<=16){static thread_local Sim<16,REAL> s;s.s0=s0;s.sm=sm;s.wantdual=dual;s.PA=gPA;s.PB=gPB;return s.run(P,p,abortS);}
 static thread_local Sim<32,REAL> s;s.s0=s0;s.sm=sm;s.wantdual=dual;s.PA=gPA;s.PB=gPB;return s.run(P,p,abortS);}
static inline Plan readplan(istream&f){Plan P;f>>P.K;P.m.resize(P.K);db s=0;for(db&x:P.m)f>>x,s+=x;string a,b;db q;while(f>>a>>b>>q)P.p.push_back({(int)stoul(a,0,16),(int)stoul(b,0,16),q});return P;}
static inline void writeplan(ostream&o,const Plan&P){o<<setprecision(10)<<P.K;for(db x:P.m)o<<" "<<x;o<<"\n";for(auto&q:P.p)o<<hex<<q.A<<" "<<q.B<<dec<<" "<<q.q<<"\n";}
