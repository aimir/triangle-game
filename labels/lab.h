// Limit of L without delay, tau, credit: types with masses, F_ij=p_i(j)p_j(i), B labels; row claims (i, label class)
#include <bits/stdc++.h>
using namespace std;typedef double db;const int KM=14;
struct Sim{int K,B;db be,m[KM],d[KM][KM],p[KM][KM],x[KM];int lab[KM];db maxS;db pi=.5;int mode=0,sh=0;db e0=.1;db (*G)(db)=nullptr;
 db F(int i,int j)const{return p[i][j]*p[j][i];}
 void init(int k,db b,const db*ms,int BB){K=k;be=b;B=BB;for(int i=0;i<K;i++){m[i]=ms[i];x[i]=0;lab[i]=0;for(int j=0;j<K;j++)d[i][j]=0,p[i][j]=1;}maxS=0;relabel();}
 db T(int i,int j)const{db s=0;for(int k=0;k<K;k++)s+=m[k]*d[i][k]*F(k,j);return s;}
 db S(int i,int j)const{return T(i,j)+T(j,i);}
 db q(int i)const{db a=0;for(int k=0;k<K;k++)a=max(a,F(i,k));return a;}
 db Rw(int i)const{db s=0;for(int k=0;k<K;k++)s+=m[k]*F(i,k);return s;}
 db L(int i)const{db a=0;for(int k=0;k<K;k++)if(F(i,k)>1e-3)a=max(a,T(i,k));return a;}
 void relabel(){if(B>=99){for(int i=0;i<K;i++)lab[i]=i;return;}if(B==1)return;
   for(int i=0;i<K;i++){db z=mode==1?x[i]:L(i);/* geometric-ish bins: first bin [0,1/(2B)) */int l=(int)floor(min(z,.999)*(B-.5)+.5);lab[i]=max(lab[i],min(l,B-1));}}
 int nl()const{return B>=99?K:B;}
 db w(int i,int l)const{db s=0;for(int k=0;k<K;k++)if(lab[k]==l)s+=m[k]*F(i,k);return s;}
 // spend c (per m_i) at i on class l; returns rest
 db cl(int i,int l,db c){db W=w(i,l);if(W<=0)return c;db mx=0;for(int k=0;k<K;k++)if(lab[k]==l)mx=max(mx,F(i,k));if(mx<1e-7)return c;db y=c/(W+1e-9);db r=0;if(y>12){r=c-12*W;y=12;}db e=exp(-y);for(int k=0;k<K;k++)if(lab[k]==l)p[i][k]*=e;return max(0.,r);}
 // level: lower the class with the largest F in small portions
 void lev(int i,db c){int n=nl();for(int it=0;it<6&&c>1e-14;it++){int b=-1;db mx=1e-6;for(int l=0;l<n;l++){db a=0;for(int k=0;k<K;k++)if(lab[k]==l)a=max(a,F(i,k));if(a>mx)mx=a,b=l;}if(b<0)return;
   db sec=0;for(int l=0;l<n;l++)if(l!=b){db a=0;for(int k=0;k<K;k++)if(lab[k]==l)a=max(a,F(i,k));sec=max(sec,a);}db W=w(i,b);db y=log(mx/max(sec*.98,1e-6));db u=min(c,W*y);if(u<=1e-15){cl(i,b,1e-12);for(int k=0;k<K;k++)if(lab[k]==b)p[i][k]*=max(sec*.98,1e-6)/mx;continue;}db r=cl(i,b,u);c-=u-r;}}
 static db rr(db a){return a;}
 // one simultaneous step
 bool step(const vector<pair<int,int>>&P,db dd){struct Q{int i,j;db s,a,b,la,lb;};vector<Q>v;for(auto&e:P){int i=e.first,j=e.second;if(F(i,j)<1e-3)continue;db s=S(i,j);maxS=max(maxS,s);v.push_back({i,j,s,q(i),q(j),L(i),L(j)});}
   if(v.empty()||maxS>1.3)return false;
   for(auto&e:v){d[e.i][e.j]+=dd;if(e.i!=e.j){d[e.j][e.i]+=dd;x[e.j]+=m[e.i]*dd;}x[e.i]+=m[e.j]*dd;}
   for(auto&e:v){db f=be*max(0.,1-e.s)*dd*(e.i==e.j?.5:1);
     if(sh>=3){ // needs: R_w<=g(L_w); sh 3: if short, in proportion; 4: end of larger L first; 5: end of smaller L first
       auto nd=[&](int w){db l=L(w);return max(0.,Rw(w)-(1-be*l+be/2*l*l));};db ni=nd(e.i)*m[e.i],nj=e.i==e.j?0:nd(e.j)*m[e.j],tot=f*m[e.i]*m[e.j];
       if(ni+nj>tot){if(sh==3){db q=tot/(ni+nj);ni*=q;nj*=q;}else{bool hi=(e.la>=e.lb)==(sh==4);if(hi){ni=min(ni,tot);nj=tot-ni;}else{nj=min(nj,tot);ni=tot-nj;}}}
       db rest=tot-ni-nj;auto cl2=[&](int i,int j,db c,bool pairc){if(c<=0)return;c/=m[i];if(pairc)c=cl(i,lab[j],c);lev(i,c);};
       cl2(e.i,e.j,rest*pi/2,true);cl2(e.j,e.i,rest*pi/2,true);cl2(e.i,e.j,ni+rest*(1-pi)/2,false);if(e.i!=e.j)cl2(e.j,e.i,nj+rest*(1-pi)/2,false);else cl2(e.i,e.i,rest*(1-pi)/2,false);continue;}db A,Bb;if(sh==0){A=e.b*G(e.a);Bb=e.a*G(e.b);}else if(sh==1)A=Bb=1;else{A=e.b*(e0+e.la);Bb=e.a*(e0+e.lb);}db sA=A/(A+Bb),sB=1-sA;
     // claims per m_i at i: f*sA*m_j
     db ci=f*sA*m[e.j],cj=f*sB*m[e.i];if(e.i==e.j){ci=f*m[e.i];cj=0;}
     auto sp=[&](int i,int j,db c){db u=c*pi;c-=u;c+=cl(i,lab[j],u);lev(i,c);};
     sp(e.i,e.j,ci);if(cj>0)sp(e.j,e.i,cj);}
   relabel();return true;}
 bool play(int A,int Bs,db amt,db h){vector<pair<int,int>>P;db mA=0,mB=0;for(int i=0;i<K;i++){if(A>>i&1)mA+=m[i];if(Bs>>i&1)mB+=m[i];}for(int i=0;i<K;i++)for(int j=i;j<K;j++)if(((A>>i&1)&&(Bs>>j&1))||((A>>j&1)&&(Bs>>i&1)))P.push_back({i,j});
   db M=max(mA,mB);int n=max(4,(int)ceil(amt/h));db dd=amt/n/M;for(int t=0;t<n;t++)if(!step(P,dd))return t>0;return true;}
};
