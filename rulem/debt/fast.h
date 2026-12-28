// Model P, fast simulator (written new for this folder; compared with ../rulen/rsim.h in cmp.txt).
// Types are simulated one by one (no grouping); all claims of one step are computed from the state at the start of the step.
// Rules: 1 pure; 2 rule N; 3 rule M(pi) (equal halves to both ends); with nm=1 rule L(pi); 6 rule N with L instead of the level; 7 the same without needs; 9 truncation rule (cc, lo); 8 rule top: all claims levelled at the end of higher level.
#pragma once
#include <bits/stdc++.h>
using namespace std;typedef double db;const int KM=16;
struct Sim{int K;db beta,m[KM],d[KM][KM],F[KM][KM],C[KM][KM],x[KM];int rule=3;db pi=.4;db maxS=0;int wi=0,wj=0;
 db cc=1.6;int lo=0,le=0; // rule 9: h(x)=min(1,cc(1-x)); left over claims: 0 higher end, 1 half each, 2 in proportion to q_w*R_w
 db h9(db x)const{return min(1.,cc*(1-x));}
 db q(int i)const{db a=0;for(int k=0;k<K;k++)a=max(a,fb(i,k));return a;}
 db Y(int i)const{db a=0;for(int k=0;k<K;k++)if(d[i][k]>0)a+=m[k]*d[i][k]*q(k);return a;} // effective level; le: level used by rule 9, 0 x, 1 L, 2 Y
 db ps[KM]={0};
 int nm=0;   // need mode: 0 U_w<=g(x_w); 1 U_w<=g(L_w), L_w = max of T_w(k) over open k
 int tg=0;db ws=.5; // target of the levelling at an end: 0 largest F; 1 share ws of it lowers F(u,k), k in N(v), v the open partner with the largest S_uv; 2 largest F*(level of k + .05); 3 share ws lowers the largest S_uv+phi(I_uv)
 void init(int k,db b,const db*ms){K=k;beta=b;for(int i=0;i<K;i++){m[i]=ms[i];x[i]=0;ps[i]=0;for(int j=0;j<K;j++)d[i][j]=C[i][j]=0,F[i][j]=1;}maxS=0;}
 db rho(int i,int j)const{return max(0.,1-beta*C[i][j]);}
 db fb(int i,int j)const{return C[i][j]*beta<1-1e-9?F[i][j]:0;}
 db T(int i,int j)const{db s=0;for(int k=0;k<K;k++)s+=m[k]*d[i][k]*fb(k,j);return s;}
 db lc[KM];bool lk[KM];db Lv(int i){if(!lk[i]){db L=0;for(int k=0;k<K;k++)if(fb(i,k)>0)L=max(L,T(i,k));lc[i]=L;lk[i]=true;}return lc[i];} // L_i, cached within a step
 db S(int i,int j)const{return T(i,j)+T(j,i);}
 db U(int i)const{db s=0;for(int k=0;k<K;k++)s+=m[k]*F[i][k]*rho(i,k);return s;}
 db g(db l)const{return 1-beta*l+beta/2*l*l;}
 void set(int i,int j,db v){if(v<1e-9)v=0;F[i][j]=F[j][i]=v;}
 // lowers the largest open F(i,k) together; c = claims divided by m_i; returns the rest
 db fill(int i,db c){for(int it=0;it<2*K+2&&c>1e-15;it++){db mx=0,nx=0,pr=0;db f[KM];for(int k=0;k<K;k++){f[k]=fb(i,k);mx=max(mx,f[k]);}if(mx<=0)break;
   for(int k=0;k<K;k++){if(f[k]>=mx-1e-12)pr+=m[k]*rho(i,k)*(k==i?.5:1);else nx=max(nx,f[k]);}db dn=pr>0?min(mx-nx,c/pr):mx-nx;for(int k=0;k<K;k++)if(f[k]>=mx-1e-12&&f[k]>0)set(i,k,mx-dn);c-=dn*pr;}return c;}
 // the same for the largest F(i,k)*w(k), only k with w(k)>0
 template<class W>db fillw(int i,db c,W w){db f[KM],z[KM];for(int k=0;k<K;k++)z[k]=w(k);for(int it=0;it<2*K+2&&c>1e-15;it++){db mx=0,nx=0,pr=0;for(int k=0;k<K;k++){f[k]=z[k]>0?fb(i,k)*z[k]:0;mx=max(mx,f[k]);}if(mx<=1e-9)break;
   for(int k=0;k<K;k++){if(f[k]>=mx*(1-1e-10))pr+=m[k]*rho(i,k)*(k==i?.5:1)/z[k];else nx=max(nx,f[k]);}db dn=pr>0?min(mx-nx,c/pr):mx-nx;for(int k=0;k<K;k++)if(f[k]>=mx*(1-1e-10)&&f[k]>0)set(i,k,(mx-dn)/z[k]);c-=dn*pr;}return c;}
 int iv=0; // definition of I_uw: 0 F F, 1 smaller of the two sums with F*rho at one end, 2 F*rho at both ends
 db phi(db I)const{return sqrt(max(0.,1-2/beta+2*I/beta));}
 db I(int u,int w)const{db a=0,b=0;for(int k=0;k<K;k++){db p=fb(u,k)*fb(w,k)*m[k];if(iv==0)a+=p;else if(iv==1)a+=p*rho(u,k),b+=p*rho(w,k);else a+=p*rho(u,k)*rho(w,k);}return iv==1?min(a,b):a;}
 // spends c at i on the pairs (i,k) that lower S_iv+phi(I_iv) most per claim, v = the open partner where it is largest; np portions
 db fillphi(int i,db c,int np=4){for(int it=0;it<np&&c>1e-15;it++){int bv=-1;db bs=-1;for(int v=0;v<K;v++)if(fb(i,v)>0){db t=T(v,i)+T(i,v)+phi(I(i,v));if(t>bs)bs=t,bv=v;}if(bv<0)break;db ph=phi(I(i,bv)),u=c/(np-it);c-=u;
   for(int q=0;q<K&&u>1e-15;q++){int bk=-1;db bg=0;for(int k=0;k<K;k++)if(fb(i,k)>0){db G=(d[bv][k]+fb(bv,k)/(beta*ph))/rho(i,k);if(G>bg)bg=G,bk=k;}if(bk<0)break;db cs=m[bk]*rho(i,bk)*(bk==i?.5:1),o=cs*F[i][bk],w=min(u,o);set(i,bk,F[i][bk]-w/cs);u-=w;}c+=u;}return c;}
 // claims c (divided by m_i m_j) on the pair; returns the rest
 db pcl(int i,int j,db c){db r=rho(i,j)*(i==j?.5:1);if(fb(i,j)<=0)return c;db o=r*F[i][j];if(c>=o){set(i,j,0);return c-o;}set(i,j,F[i][j]-c/r);return 0;}
 struct Pl{int i,j;db f,ti,tj,ni,nj;};
 bool play1(const pair<int,int>*L,int n,db dd){static thread_local Pl P[KM*KM];int np=0;for(int q=0;q<n;q++){int i=L[q].first,j=L[q].second;if(fb(i,j)<=0)continue;Pl p;p.i=i;p.j=j;p.ti=T(i,j);p.tj=T(j,i);db s=p.ti+p.tj;if(s>maxS)maxS=s,wi=i,wj=j;p.f=max(0.,1-s);P[np++]=p;}
  if(!np)return false;
  for(int q=0;q<np;q++){int i=P[q].i,j=P[q].j;db ai[KM],aj[KM];for(int b=0;b<K;b++)ai[b]=m[j]*(d[j][b]+(b==i?.5*dd:0))*dd,aj[b]=m[i]*(d[i][b]+(b==j?.5*dd:0))*dd;
    for(int b=0;b<K;b++){C[i][b]+=ai[b];C[b][i]+=ai[b];if(i!=j){C[j][b]+=aj[b];C[b][j]+=aj[b];}}
    d[i][j]+=dd;if(i!=j){d[j][i]+=dd;x[j]+=m[i]*dd;}x[i]+=m[j]*dd;}
  // needs: share of the play that brings U_w back to g(x_w) after the forced claims, but never more than the rate 1-x_w-T_partner(w)
  db ex[KM],x0[KM];for(int i=0;i<K;i++)ex[i]=-1,x0[i]=0;for(int q=0;q<np;q++){x0[P[q].i]+=m[P[q].j]*dd;if(P[q].i!=P[q].j)x0[P[q].j]+=m[P[q].i]*dd;}
  auto need=[&](int w,db t,db f){if(nm==0){if(ex[w]<0)ex[w]=max(0.,U(w)-g(x[w]))/(beta*x0[w]);return min(f,min(ex[w],max(0.,1-x[w]+x0[w]-t)));}
   if(ex[w]<0){db L=0;for(int k=0;k<K;k++)if(fb(w,k)>0)L=max(L,T(w,k));ex[w]=max(0.,U(w)-g(L))/(beta*x0[w]);}return min(f,min(ex[w],max(0.,1-t)));};
  for(int q=0;q<np;q++){Pl&p=P[q];p.ni=need(p.i,p.tj,p.f);p.nj=need(p.j,p.ti,p.f);}
  for(int i=0;i<K;i++)lk[i]=false;db lv[KM]={0};for(int q=0;q<np;q++){Pl&p=P[q];int i=p.i,j=p.j;db f=p.f,B=beta*dd*(i==j?.5:1);db pr=f,li=0,lj=0;
   if(i==j){if(rule!=1){pr=rule==3?max(2*p.ni-f,pi*f):rule>=30?0:rule>=20?max(2*p.ni-f,0.):rule>=7?0:p.ni;li=f-pr;}}
   else if(rule==9){pr=0;auto dem=[&](int w){db t=h9(le==0?x[w]:le==1?Lv(w):Y(w)),c=0;for(int k=0;k<K;k++){db a=fb(w,k);if(a>t)c+=m[k]*rho(w,k)*(k==w?.5:1)*(a-t);}return min(f,c/(beta*x0[w]));};li=dem(i);lj=dem(j);if(li+lj>f){db z=f/(li+lj);li*=z;lj*=z;}db r=f-li-lj;if(lo==1)li+=r/2,lj+=r/2;else if(le==0?x[i]>=x[j]:le==1?Lv(i)>=Lv(j):Y(i)>=Y(j))li+=r;else lj+=r;}
   else if(rule==8){pr=0;if(x[i]>=x[j])li=f;else lj=f;}
   else if(rule>=20&&rule<40){ // debt rules: 20+k with needs, 30+k without. k=0 unserved level, 1 x*q, 2 q/(1-x), 3 unserved level * q, 4 unserved/(1-x)
     int k=rule%10;auto D=[&](int w){db Q=this->q(w);return k==0?ps[w]:k==1?x[w]*Q:k==2?Q/max(1e-6,1-x[w]):k==3?ps[w]*Q:ps[w]/max(1e-6,1-x[w]);};db a=D(i),b=D(j);if(rule>=30)p.ni=p.nj=0;
     bool hi=fabs(a-b)>1e-12?a>b:x[i]>=x[j];db av=f*(1-pi);if(hi)li=min(av,f-p.nj),pr=f-li;else lj=min(av,f-p.ni),pr=f-lj;}
   else if(rule==2||rule==6||rule==7){bool hi=rule==2?x[i]>=x[j]:Lv(i)>=Lv(j);if(rule==7)p.ni=p.nj=0;if(hi)li=f-p.nj,pr=p.nj;else lj=f-p.ni,pr=p.ni;}
   else if(rule==3){db av=f*(1-pi),ci=f-p.nj,cj=f-p.ni;li=min(ci,av/2);lj=min(cj,av-li);li=min(ci,av-lj);pr=f-li-lj;}
   {db f0=max(f,1e-12);if(i==j)ps[i]+=m[i]*dd*.5;else{ps[i]+=m[j]*dd*(1-min(1.,li/f0));ps[j]+=m[i]*dd*(1-min(1.,lj/f0));}}
   db r=pcl(i,j,pr*B);if(r>1e-15){db s=li+lj;if(s>0){li+=r/B*li/s;lj+=r/B*lj/s;}else li+=r/B;}
   lv[i]+=li*B*m[j];lv[j]+=lj*B*m[i];}
  for(int i=0;i<K;i++)if(lv[i]>0){db c=lv[i];if(tg==1){db a=c*ws;c-=a;for(int it=0;it<3&&a>1e-15;it++){int bv=-1;db bs=0;for(int v=0;v<K;v++)if(fb(i,v)>0){db t=T(v,i);if(t>1e-6){db S_=t+T(i,v);if(S_>bs)bs=S_,bv=v;}}if(bv<0)break;db u=a/(3-it);a-=u;a+=fillw(i,u,[&](int k){return d[bv][k]>0?1.:0.;});}c+=a;}
    if(tg==3){db a=c*ws;c-=a;c+=fillphi(i,a);}
    if(tg==2)c=fillw(i,c,[&](int k){return x[k]+.05;});fill(i,c);}
  return true;}
 // play the sets A x B: level of A grows by amt, in steps of about h (at least nmin steps)
 bool play(int A,int B,db amt,db h,int nmin=6,int fixed=0){pair<int,int>L[KM*KM];int n=0;db mA=0,mB=0;for(int i=0;i<K;i++){if(A>>i&1)mA+=m[i];if(B>>i&1)mB+=m[i];}
  for(int i=0;i<K;i++)for(int j=i;j<K;j++)if(((A>>i&1)&&(B>>j&1))||((A>>j&1)&&(B>>i&1)))L[n++]={i,j};
  amt=min(amt,1.5*mB/max(mA,mB));int nn=fixed?fixed:max(nmin,(int)ceil(amt*max(1.,mA/mB)/h));db dd=amt/nn/mB;for(int t=0;t<nn;t++)if(!play1(L,n,dd))return t>0;return true;}
};
