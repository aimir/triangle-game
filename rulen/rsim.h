// Model P in product form W = F*rho (basic parts from ../smallcase/psim.h). All plays are allowed, no type is special.
// Rules: 1 pure; 20,421,423,.. ledger rules (divert what an edge can spare); 3010,3020 only the higher end diverts, restricted targets;
// 4020 rule N, state version; 4040 rule N, rate version; 4050 rule N, rate version with exact water filling; 4001,4004 need first with other targets; 4030 levelling without need; 5020 need first + closing phase;
// 6000 rule W of small_heavy.tex with parameters from the environment (ELL LAM TT SIGW GAM MU); 6001 without closing phase, 6002 without levelling; CAP = class restriction.
#include <bits/stdc++.h>
using namespace std;typedef double db;const int KM=44;
struct Play{int A,B;db amt;};
struct Sim{int nfix=0; /* >0: fixed number of steps per play */ int K;db beta,m[KM],d[KM][KM],F[KM][KM],R[KM][KM];int g[KM],G;db M[KM];int rp[KM];
 int rule=1;db par=1,phi0=.7,sigx=.8,ell=.05,mu5=.1,nex=1e-3 /* rule N: small extra share for the lower end */,debt[KM],lamW=.3,tW=.35,sigW=.55,gamW=.4,muW=.15,capA=2;bool out=false; /* capA: class restriction, the run ends when the mass of level > ell exceeds capA */ db maxS=0,thr=1e-4;int wi=-1,wj=-1;db om[KM],X[KM];db maxXX=0;db minQ=1e9;int wq=-1;db two=0,maxS2=0;int key_=0;db rfl=.12; /* key 2: ratio 1-(1-S)/(1-larger level), only pairs with 1-level >= rfl (near the end of a star the steps are too coarse) */int wi2=-1,wj2=-1;
 // parameters of rule W and the class restriction from the environment: ELL LAM TT SIGW GAM MU CAP
 void envpar(){static auto en=[](const char*n,db d){char*e=getenv(n);return e?atof(e):d;};static db P_[7]={en("ELL",.05),en("LAM",.3),en("TT",.35),en("SIGW",.55),en("GAM",.4),en("MU",.15),en("CAP",2)};ell=P_[0];lamW=P_[1];tW=P_[2];sigW=P_[3];gamW=P_[4];muW=P_[5];capA=P_[6];static db nx=en("NEX",1e-3);nex=nx;}
 void init(int k,db b,const db*ms){envpar();K=k;beta=b;for(int i=0;i<K;i++){m[i]=ms[i];g[i]=0;for(int j=0;j<K;j++)d[i][j]=0,F[i][j]=R[i][j]=1;}groups();fill(debt,debt+KM,0.);maxS=0;maxS2=0;maxXX=0;minQ=1e9;out=false;}
 void groups(){G=0;for(int i=0;i<K;i++)G=max(G,g[i]+1);for(int x=0;x<G;x++)M[x]=0,rp[x]=-1;for(int i=0;i<K;i++){M[g[i]]+=m[i];if(rp[g[i]]<0)rp[g[i]]=i;}}
 void regroup(int A,int B){int id[KM],n=0;int ng[KM];for(int i=0;i<K;i++){ng[i]=-1;int ki=g[i]*4+((A>>i)&1)*2+((B>>i)&1);for(int j=0;j<i;j++){int kj=g[j]*4+((A>>j)&1)*2+((B>>j)&1);if(ki==kj){ng[i]=ng[j];break;}}if(ng[i]<0)ng[i]=n++;}(void)id;copy(ng,ng+K,g);groups();}
 void rho(){for(int a=0;a<K;a++)for(int b=a;b<K;b++){db s=0;for(int k=0;k<K;k++)s+=m[k]*d[a][k]*d[k][b];R[a][b]=R[b][a]=max(0.,1-beta*s);}}
 db FF(int a,int b)const{return R[a][b]>1e-9?F[a][b]:0;}
 db T(int i,int j)const{db s=0;for(int k=0;k<K;k++)s+=m[k]*d[i][k]*FF(k,j);return s;}
 db S(int i,int j)const{return T(i,j)+T(j,i);}
 db f(int x,int y)const{return FF(rp[x],rp[y]);} db r(int x,int y)const{return R[rp[x]][rp[y]];}
 void setF(int x,int y,db v){if(v<1e-9)v=0;for(int a=0;a<K;a++)for(int b=0;b<K;b++)if((g[a]==x&&g[b]==y)||(g[a]==y&&g[b]==x))F[a][b]=v;}
 db cost(int x,int y)const{return (x==y?.5:1)*M[x]*M[y]*r(x,y);}
 db claim(int x,int y,db c){db o=cost(x,y)*f(x,y);if(o<=0||c<=0)return 0;db u=min(c,o);setF(x,y,f(x,y)-u/cost(x,y));return u;}
 void weights(){int md=rule%10;for(int x=0;x<G;x++){db a=0,mx=0,ub=0;for(int y=0;y<G;y++){ub+=M[y]*f(x,y)*r(x,y);a+=M[y]*f(x,y)*((rule/100)%10==1?r(x,y):1);mx=max(mx,f(x,y));}int w=(rule/100)%10;om[x]=w==2?mx:w==3?sqrt(a):w==4?sqrt(ub):a;}
  for(int x=0;x<G;x++){X[x]=0;for(int y=0;y<G;y++)X[x]+=M[y]*d[rp[x]][rp[y]]*om[y];}(void)md;}
 db key(int u,int k){int a=rp[u],b=rp[k];switch(rule%10){case 0:return S(a,b);case 1:return X[k];case 2:return f(u,k)*(X[u]+X[k]);case 3:{ // reduction of threats at u and k per unit cost
   return (X[k])/max(r(u,k),.05);}case 4:return S(a,b)/max(r(u,k),.05);case 5:return T(b,a);case 6:return f(u,k);case 7:return T(a,b);case 8:return T(a,b)+.5*T(b,a);case 9:return T(a,b)+X[k];}return 0;}
 db spend(int u,db c){for(int it=0;it<G&&c>1e-15;it++){int bk=-1;db bv=-1;for(int k=0;k<G;k++)if(f(u,k)>0){db v=key(u,k);if(v>bv+1e-12)bv=v,bk=k;}if(bk<0)break;c-=claim(u,bk,c);}return c;}
 db lev(int x)const{db s=0;for(int k=0;k<K;k++)s+=m[k]*d[rp[x]][k];return s;}
 void spendlow(int u,db c){for(int it=0;it<G&&c>1e-15;it++){int bk=-1;db bv=0;for(int k=0;k<G;k++)if(f(u,k)>bv)bv=f(u,k),bk=k;if(bk<0)break;c-=claim(u,bk,c);}}

 // exact water filling at u: lowers the largest F(u,k) together; returns what could not be spent
 db fillx(int u,db c){for(int it=0;it<3*G+3&&c>1e-16;it++){db mx=0,nx=0,pr=0;for(int k=0;k<G;k++)mx=max(mx,f(u,k));if(mx<=0)break;for(int k=0;k<G;k++){db w=f(u,k);if(w>=mx-1e-12)pr+=cost(u,k);else nx=max(nx,w);}
   if(pr<=0)break;db dn=min(mx-nx,c/pr);for(int k=0;k<G;k++)if(f(u,k)>=mx-1e-12&&f(u,k)>0)setF(u,k,mx-dn);c-=dn*pr;}return c;}
 db qmax(int u)const{db q=0;for(int k=0;k<G;k++)q=max(q,f(u,k));return q;}
 db Uop(int u)const{db q=0;for(int k=0;k<G;k++)q+=M[k]*f(u,k)*r(u,k);return q;}
 // RULE M (codes 7ab0): both ends get what they need (rate version), the rest is spread over both ends by water filling.
 // l_u <= f - need_v, l_v <= f - need_u, remainder on the pair. a: weights of the ends (0 equal, 1 level, 2 open mass, 3 largest F, 4 level*q, 5 higher end only as far as allowed, rest lower end, 6 lower end first)
 // b: share b/10 of the free part goes on the pair itself.
 void both(int x,int y,db c){if(c<=0)return;int a=(rule/100)%10,b=(rule/10)%10;int rx=rp[x],ry=rp[y];db fr=max(1e-9,1-S(rx,ry));auto g=[&](db l){return beta/2*(1-l)*(1-l)-beta/2+1;};
  db lx=lev(x),ly=lev(y);if(x==y){db e=max(0.,Uop(x)-g(lx))*M[x]/2;db n=min(c,min(e,c/fr*max(0.,1-lx-T(rx,rx))));n=max(n,c*b/10.);c-=claim(x,x,n);c=fillx(x,c);return;}
  db nx=min(max(0.,Uop(x)-g(lx))*M[x],c/fr*max(0.,1-lx-T(ry,rx))),ny=min(max(0.,Uop(y)-g(ly))*M[y],c/fr*max(0.,1-ly-T(rx,ry)));nx=min(nx,c);ny=min(ny,c);
  db cx=c-ny,cy=c-nx,av=c*(1-b/10.); // caps for levelling at x, at y
  db wx=1,wy=1;if(a==1)wx=lx+1e-9,wy=ly+1e-9;if(a==2)wx=Uop(x)+1e-9,wy=Uop(y)+1e-9;if(a==3)wx=qmax(x),wy=qmax(y);if(a==4)wx=lx*qmax(x)+1e-9,wy=ly*qmax(y)+1e-9;
  if(a==5||a==6){bool hx=lx>=ly;if(a==6)hx=!hx;wx=hx?1:1e-9;wy=hx?1e-9:1;}
  db qx=min(cx,av*wx/(wx+wy)),qy=min(cy,av-qx);qx=min(cx,av-qy);db p=c-qx-qy;p-=claim(x,y,p);db l=fillx(x,qx)+fillx(y,qy)+max(0.,p);if(l>1e-15)l-=claim(x,y,l);if(l>1e-15)l=fillx(x,l);if(l>1e-15)fillx(y,l);}
 void freeclaims(int x,int y,db c){
  if(rule==1){claim(x,y,c);return;}                    // pure rule
  if(rule>=7000&&rule<8000){both(x,y,c);return;}
  if(rule>=6000){ // rule W of the tex file. phases by the higher level lx: <=ell pure; (ell,lamW) closing phase; [lamW,1-tW) pure; >=1-tW late. rule 6001: no closing phase, 6002: no levelling in the late phase (controls)
   db lx=lev(x),ly=lev(y);if(ly>lx)swap(x,y),swap(lx,ly);db fr=1-S(rp[x],rp[y]);if(fr<=1e-12||c<=0)return;db left=0;
   if(lx>ell&&lx<lamW&&ly<=ell&&rule!=6001){db e=0;for(int k=0;k<G;k++)e+=M[k]*(1-f(x,k));db q=min(fr,gamW*max(0.,e-muW));db cd=c*q/fr;c-=cd;left=cd;
    for(int it=0;it<G&&left>1e-15;it++){int bk=-1;db bv=ell;for(int k=0;k<G;k++)if(f(x,k)>0){db lk=lev(k);if(lk>bv)bv=lk,bk=k;}if(bk<0)break;left-=claim(x,bk,left);}}
   else if(lx>=1-tW&&rule!=6002){db q=min(fr,sigW*(1-lx));left=c*q/fr;c-=left;for(int it=0;it<G&&left>1e-15;it++){db q1=0,q2=0;for(int k=0;k<G;k++)q1=max(q1,f(x,k));if(q1<=0)break;for(int k=0;k<G;k++){db v=f(x,k);if(v<q1*(1-1e-9)&&v>q2)q2=v;}
      db co=0;for(int k=0;k<G;k++)if(f(x,k)>=q1*(1-1e-9)&&f(x,k)>0)co+=cost(x,k);if(co<=0)break;db dq=min(q1-q2,left/co);for(int k=0;k<G;k++)if(f(x,k)>=q1*(1-1e-9)&&f(x,k)>0){setF(x,k,f(x,k)-dq);}left-=dq*co;}}
   c+=max(0.,left);db o=c-claim(x,y,c);if(o>1e-15)spendlow(x,o);return;}
  if(rule>=4000){ // needs-first rule: v (lower level) gets on u x v only what keeps U_v <= (1-X_v)^2, X_v = sum m d (1-phi0*eps); the rest is spent at u, rule%10: 0 waterfill, 1 largest S, 2 largest T_u, 4 potential sum W/(1-S)^2
   db lx=lev(x),ly=lev(y);if(ly>lx)swap(x,y),swap(lx,ly);int tg=rule%10,md=(rule/10)%10;db X_=0,U_=0;for(int z=0;z<G;z++){U_+=M[z]*f(y,z)*r(y,z);db e=0;for(int k=0;k<G;k++)e+=M[k]*(1-f(z,k));X_+=M[z]*d[rp[y]][rp[z]]*(1-phi0*e);}
   db Q=(md==2?1-beta*X_+beta/2*X_*X_:(1-X_)*(1-X_))-U_;if(md==3)Q=1;if(rule>=5000)Q+=debt[rp[y]];db need=max(0.,-Q)*M[y]+nex*c;if(md==1&&lx-ly<1e-9)need=c;if(md>=4){Q=beta/2*(1-X_)*(1-X_)-beta/2+1-U_;if(md==5)nex=0;need=max(0.,-Q)*M[y]+nex*c;db fr=max(1e-9,1-S(rp[x],rp[y]));need=min(need,c/fr*max(0.,1-ly-T(rp[x],rp[y]))+nex*c);} /* 4040: rate version, never more than the need of this play, old debt is not repaid */
   
   if(rule>=5000&&ly<=ell&&lx>ell){ // rule 5000: u may borrow from a light leaf v at most par*(eps_u-mu) to close its pairs to other heavy types (level > ell); the debt of v is recorded
    db eu=0;for(int k=0;k<G;k++)eu+=M[k]*(1-f(x,k));db fr=1-S(rp[x],rp[y]);db cd=fr>1e-9?min(need,c/fr*max(0.,par*(eu-mu5))):0;db left=cd;
    for(int it=0;it<G&&left>1e-15;it++){int bk=-1;db bv=ell;for(int k=0;k<G;k++)if(f(x,k)>0){db lk=lev(k);if(lk>bv)bv=lk,bk=k;}if(bk<0)break;left-=claim(x,bk,left);}
    cd-=left;need-=cd;c-=cd;for(int i=0;i<K;i++)if(g[i]==y)debt[i]+=cd/M[y];}
   c-=claim(x,y,min(c,need));
   // 4050: as 4040, but the largest F at u are lowered exactly together (water filling), as the text of rule N says. 4020/4040 spend a whole step on one of them and can overshoot when types are tiny.
   auto fill=[&](int u,db c){for(int it=0;it<3*G+3&&c>1e-16;it++){db mx=0,nx=0,pr=0;for(int k=0;k<G;k++)mx=max(mx,f(u,k));if(mx<=0)break;for(int k=0;k<G;k++){db w=f(u,k);if(w>=mx-1e-12)pr+=cost(u,k);else nx=max(nx,w);}
     if(pr<=0)break;db dn=min(mx-nx,c/pr);for(int k=0;k<G;k++)if(f(u,k)>=mx-1e-12&&f(u,k)>0)setF(u,k,mx-dn);c-=dn*pr;}return c;};
   auto dostar=[&](int u,db c){if(md==5)return fill(u,c);for(int it=0;it<G+1&&c>1e-15;it++){int bk=-1;db bv=-1;db q=c;
     if(tg==0){for(int k=0;k<G;k++)if(f(u,k)>bv&&f(u,k)>0)bv=f(u,k),bk=k;}
     else{db sv[KM],w[KM];for(int k=0;k<G;k++){sv[k]=min(.999,S(rp[u],rp[k]));w[k]=M[k]*f(u,k)*r(u,k)/pow(1-sv[k],3)*2;}
      for(int k=0;k<G;k++)if(f(u,k)>0){db v=0;if(tg==1)v=sv[k];else if(tg==2)v=T(rp[u],rp[k]);else{v=1/pow(1-sv[k],2);for(int b=0;b<G;b++)v+=w[b]*d[rp[b]][rp[k]]/max(.02,r(u,k));}if(v>bv+1e-12)bv=v,bk=k;}}
     if(bk<0)return c;c-=claim(u,bk,q);}return c;};
   if(lx-ly>1e-9||x==y)c=dostar(x,c);else{db l=dostar(x,c/2);l+=dostar(y,c/2);c=l;}if(c>1e-15)dostar(y,c);return;}
  if(rule>=3000){ // star rule: only the end u with the higher level diverts, at most par*(eps_u-phi0), eps_u = share of pairs at u already claimed; rule%10: target
   db lx=lev(x),ly=lev(y);if(ly>lx)swap(x,y),swap(lx,ly);int a=rp[x],b=rp[y];db fr=1-S(a,b);if(fr<=1e-12||c<=0)return;int tg=rule%10,md=(rule/10)%10;
   auto div=[&](int u,int v,db lu,db share){db e=0;for(int z=0;z<G;z++)e+=M[z]*(1-f(u,z));db q=min(share*fr,max(0.,par*(e-phi0)));db cc=c*q/fr,left=cc;
     for(int it=0;it<G&&left>1e-15;it++){int bk=-1;db bv=-1;for(int k=0;k<G;k++)if(f(u,k)>0){db lk=lev(k),v=tg==0?lk:tg==1?S(rp[u],rp[k]):tg==2?lk+1e-3*f(u,k):tg==3?T(rp[k],rp[u]):tg==4?f(u,k)*lk:lk/max(.02,r(u,k));if(md==1&&lu+lk<.5)continue;if(md==2&&lu+lk<.8)continue;if(md==3&&lk<.05)continue;if(v>bv+1e-12)bv=v,bk=k;}if(bk<0)break;left-=claim(u,bk,left);}
     return cc-left;};
   db sp=0;if(lx-ly>1e-9)sp=div(x,y,lx,sigx);else sp=div(x,y,lx,sigx/2)+(x!=y?div(y,x,ly,sigx/2):0);c-=sp;c-=claim(x,y,c);if(c>1e-15)spendlow(x,c);return;}
  // ledger rule
  int a=rp[x],b=rp[y];db tx=T(a,b),ty=T(b,a),fr=1-tx-ty;if(fr<=1e-12||c<=0)return;db cu=max(0.,1-ty-(1-X[y])*om[x])*par,cv=max(0.,1-tx-(1-X[x])*om[y])*par;
  if((rule/1000)==1){if(f(x,y)>phi0)cu=cv=0;}
  if(cu+cv>fr){db q=fr/(cu+cv);cu*=q;cv*=q;}db c0=c/fr;c-=c0*(cu+cv);c-=claim(x,y,c);db l=spend(x,c0*cu);l+=spend(y,c0*cv);l+=max(0.,c);if(l>1e-15){l=claim(x,y,l)>0?0:l;if(l>1e-15)spend(x,l/2),spend(y,l/2);}}
 void look(){for(int a=0;a<K;a++)for(int b=a;b<K;b++)if(min(m[a],m[b])>=thr&&FF(a,b)>0&&min(m[a],m[b])*FF(a,b)*R[a][b]>=thr*1e-3){db ta=T(a,b),tb=T(b,a),s=ta+tb;if(key_){db p=1-level(a),q=1-level(b);if(key_==3){if(min(a,b)!=0||max(a,b)!=1)continue;p=min(p,q);s=(s-(1-p))/max(.004,p);}else if(key_==2&&min(p,q)<rfl)continue;else s=key_==1?s-(1-p-q+sqrt(p*p+q*q))+1:1-(1-s)/min(p,q);}if(s>maxS)maxS=s,wi=a,wj=b;if(min(ta,tb)>=two&&s>maxS2)maxS2=s,wi2=a,wj2=b;}}
 void lookQ(){for(int x=0;x<G;x++){db U=0;for(int y=0;y<G;y++)U+=M[y]*f(x,y)*r(x,y);db q=(1-X[x])*(1-X[x])-U;if(q<minQ)minQ=q,wq=rp[x];}}
 bool play(int A,int B,db amt,db h){regroup(A,B);db mB=0;for(int b=0;b<K;b++)if(B>>b&1)mB+=m[b];db mA=0;for(int a=0;a<K;a++)if(A>>a&1)mA+=m[a];
  amt=min(amt,1.5*mB/max(mA,mB));int nn=max(1,(int)ceil(amt*max(1.,max(mA,.3)/mB)/h));if(nfix>0)nn=nfix;db dd=amt/nn/mB;rho();bool any=false;
  for(int t=0;t<nn;t++){array<db,3>P[1024];int np=0;bool op=false;for(int x=0;x<G;x++)for(int y=x;y<G;y++){int a=rp[x],b=rp[y];bool pl=((A>>a&1)&&(B>>b&1))||((A>>b&1)&&(B>>a&1));if(!pl||f(x,y)<=0)continue;
     db s=S(a,b);op=true;P[np++]={(db)x,(db)y,beta*max(0.,1-s)*(x==y?.5:1)*M[x]*M[y]*dd};}
   if(!op)return any;any=true;
   for(int i=0;i<np;i++){int x=P[i][0],y=P[i][1];for(int a=0;a<K;a++)for(int b=0;b<K;b++)if((g[a]==x&&g[b]==y)||(g[a]==y&&g[b]==x))d[a][b]+=dd;}
   if(capA<1){db a=0;for(int k=0;k<K;k++)if(level(k)>ell)a+=m[k];if(a>capA){out=true;return false;}}rho();weights();lookQ();for(int i=0;i<np;i++)freeclaims(P[i][0],P[i][1],P[i][2]);look();if(maxS>1.5)return true;}
  return true;}
 db level(int i)const{db s=0;for(int k=0;k<K;k++)s+=m[k]*d[i][k];return s;}
};
