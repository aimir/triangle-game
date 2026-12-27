// Structured search with many blocks; only rows i,j change in a play, so a step costs O(K).
// usage: fam FAMILY N MODE seed time HS KAP [file to continue from]
// FAMILY 1: k stars blocks itself, A = prepared partner of j.  FAMILY 2: prepared A for j, B for k.  +10: extra random plays appended.
// MODE 0: (P)-1 ; 14: 1-(1-T-x)/sqrt u ; 1: (D*) log(a^2/Lam) with mean cross threat >= KAP ; 3: (D) at the end with cross threat unrestricted ; 21: like 1 but only for vertices j,k,A,B with >=2 partners and level on A/B >= KAP of total
#include <bits/stdc++.h>
using namespace std; typedef double D; const int KM=48; int K,MODE; D HS=.05,KAP=0,ZET=0; mt19937_64 rng;
D Un(){return uniform_real_distribution<D>(0,1)(rng);} D No(){return normal_distribution<D>(0,1)(rng);}
struct Pl{int a,b;D t;}; struct G{vector<D> lm;vector<Pl> p;}; struct R{D v=-99;int p=0,i=0,j=0;D q[8]={0};};
D m[KM],d[KM][KM],W[KM][KM];
struct Rec{D dx,S,T;int r;D xr;};static vector<array<D,KM>> rowC[KM];
// derivative of rows i,j per unit delta; wi,wj rows; dij current
static inline void der(int i,int j,const D*wi,const D*wj,D dij,D*gi,D*gj,D&S){
  if(i==j){S=0;for(int k=0;k<K;k++)S+=2*m[k]*(k==i?dij:d[i][k])*wi[k];for(int k=0;k<K;k++)gi[k]=-2*m[i]*(k==i?2*dij:d[i][k])*wi[k];gi[i]-=2*(1-S);return;}
  S=0;for(int k=0;k<K;k++){D di=k==j?dij:d[i][k],dj=k==i?dij:d[j][k];S+=m[k]*(di*wj[k]+dj*wi[k]);}
  for(int k=0;k<K;k++){D di=k==j?dij:d[i][k],dj=k==i?dij:d[j][k];gj[k]=-2*m[i]*di*wj[k];gi[k]=-2*m[j]*dj*wi[k];}
  gj[j]*=2;gi[i]*=2; D x=gi[j]+gj[i];gi[j]=gj[i]=x-2*(1-S);}
R sim(const G&g,D hs,bool pr=false){D mx=-1e9;for(D x:g.lm)mx=max(mx,x);D z=0;for(int i=0;i<K;i++){m[i]=exp(g.lm[i]-mx);z+=m[i];}for(int i=0;i<K;i++)m[i]/=z;for(int a=0;a<K;a++)for(int b=0;b<K;b++)d[a][b]=0,W[a][b]=1;
  static vector<Rec> rec[KM];if(MODE==1||MODE==21||MODE==22||MODE>=24)for(int i=0;i<K;i++)rec[i].clear(),rowC[i].clear();R best;
  auto ev=[&](int p,int only1,int only2){D x[KM];for(int a=0;a<K;a++){x[a]=0;for(int r=0;r<K;r++)x[a]+=m[r]*d[a][r];}
    for(int j=0;j<K;j++){for(int k=0;k<K;k++){if(j!=only1&&j!=only2&&k!=only1&&k!=only2)continue;if(W[j][k]<1e-6)continue;D T=0,u=0;for(int r=0;r<K;r++)T+=m[r]*d[j][r]*W[r][k],u+=m[r]*W[r][j]*W[r][k];
      D v;if(MODE==23){D T2=0;for(int r=0;r<K;r++)T2+=m[r]*d[k][r]*W[r][j];D z=min(T,T2);v=z<KAP?-1+z:T+T2-1;}else v=MODE==0?T+x[k]+sqrt(u)-1:(u<1e-9?-9:1-(1-T-x[k])/sqrt(u));if(v>best.v){best.v=v;best.p=p;best.i=j;best.j=k;D q[8]={T,x[k],u,x[j],W[j][k]};memcpy(best.q,q,sizeof q);}}}};
  int np=g.p.size();for(int p=0;p<np;p++){int i=g.p[p].a,j=g.p[p].b;D M=max(m[i],m[j]);D tot=1/(1+exp(-g.p[p].t))/M,done=0;int n=0;D S;D gi1[KM],gj1[KM],gi2[KM],gj2[KM],gi3[KM],gj3[KM],gi4[KM],gj4[KM],wi[KM],wj[KM];
    while(done<tot*(1-1e-12)&&n<5000){if(W[i][j]<=1e-10)break;D*Wi=W[i],*Wj=W[j];der(i,j,Wi,Wj,d[i][j],gi1,gj1,S);if(S>=1)break;
      D dm=0;for(int k=0;k<K;k++)dm=max({dm,m[i]*d[i][k],m[j]*d[j][k]});D h=min({tot-done,hs/M,hs/(dm+1e-300)});D lim=W[i][j]/(2*(1-S));bool last=false;if(h>.5*lim){if(W[i][j]<1e-7){h=min(h,lim);last=true;}else h=min(h,.5*lim);}
      D S0=S,x;D Tb=0,Ta=0;if(MODE==1||MODE==21||MODE==22||MODE>=24)for(int k=0;k<K;k++){Tb+=m[k]*d[i][k]*Wj[k];Ta+=m[k]*d[j][k]*Wi[k];}
      for(int k=0;k<K;k++)wi[k]=Wi[k]+h/2*gi1[k],wj[k]=Wj[k]+h/2*(i==j?gi1[k]:gj1[k]);der(i,j,wi,wj,d[i][j]+h/2,gi2,gj2,x);
      for(int k=0;k<K;k++)wi[k]=Wi[k]+h/2*gi2[k],wj[k]=Wj[k]+h/2*(i==j?gi2[k]:gj2[k]);der(i,j,wi,wj,d[i][j]+h/2,gi3,gj3,x);
      for(int k=0;k<K;k++)wi[k]=Wi[k]+h*gi3[k],wj[k]=Wj[k]+h*(i==j?gi3[k]:gj3[k]);der(i,j,wi,wj,d[i][j]+h,gi4,gj4,x);
      for(int k=0;k<K;k++){D a=max(0.,Wi[k]+h/6*(gi1[k]+2*gi2[k]+2*gi3[k]+gi4[k]));wi[k]=a;if(i!=j)wj[k]=max(0.,Wj[k]+h/6*(gj1[k]+2*gj2[k]+2*gj3[k]+gj4[k]));}
      if(last){wi[j]=0;if(i!=j)wj[i]=0;}
      for(int k=0;k<K;k++){Wi[k]=wi[k];W[k][i]=wi[k];}if(i!=j)for(int k=0;k<K;k++){W[j][k]=wj[k];W[k][j]=wj[k];}
      d[i][j]+=h;if(i!=j)d[j][i]=d[i][j];done+=h;n++;
      if(MODE==1||MODE==21||MODE==22||MODE>=24){D Tb2=0,Ta2=0;for(int k=0;k<K;k++){Tb2+=m[k]*d[i][k]*W[j][k];Ta2+=m[k]*d[j][k]*W[i][k];}Tb=(Tb+Tb2)/2;Ta=(Ta+Ta2)/2;D xi=0,xj=0;if(MODE>=24)for(int k=0;k<K;k++)xi+=m[k]*d[i][k],xj+=m[k]*d[j][k];rec[i].push_back({h*m[j],Ta+Tb,Ta,j,xj});if(i!=j)rec[j].push_back({h*m[i],Ta+Tb,Tb,i,xi});
        if(MODE==25){array<D,KM> q;for(int k=0;k<K;k++)q[k]=W[j][k];rowC[i].push_back(q);if(i!=j){for(int k=0;k<K;k++)q[k]=W[i][k];rowC[j].push_back(q);}}}
      else if(MODE!=3&&n%6==0&&p>np/3)ev(p,i,j);}
    if(MODE==0||MODE==14||MODE==23)ev(p,i,j);
    if(pr&&done>0){printf(" (%d,%d) %.6g%s",i,j,done*M,W[i][j]<=1e-10?"c":"");if(p%6==5)puts("");}}
  if(pr)puts("");
  if(MODE==24)for(int i=0;i<K;i++){D X=0,l=0,Th=0;for(auto&e:rec[i]){X+=e.dx*e.xr;Th+=e.dx*e.T;l+=e.dx;if(l<KAP)continue;D v=X/((1-l)*(1-l)+1e-7);if(v>best.v){best.v=v;best.i=i;best.q[0]=l;best.q[1]=X;best.q[2]=Th;}}}
  if(MODE==25)for(int i=0;i<K;i++){auto&r=rec[i];int n=r.size();if(!n)continue;for(int t=0;t<n;t+=max(1,n/40)){D z=0;for(int s2=0;s2<n;s2++)z+=r[s2].dx*rowC[i][t][r[s2].r];D v=r[t].xr+z-1;if(v>best.v){best.v=v;best.i=i;best.q[0]=r[t].xr;best.q[1]=z;}}}
  if(MODE==22)for(int i=0;i<K;i++){auto&r=rec[i];int n=r.size();if(n<4)continue;D L=0;for(auto&e:r)L+=e.dx;if(L<1e-6)continue;vector<int> o(n);iota(o.begin(),o.end(),0);sort(o.begin(),o.end(),[&](int x,int y){return r[x].S>r[y].S;});vector<char> e(n,0);D a=0,c=0,tt=0;vector<D> th0;for(int q=0;q<14;q++)th0.push_back(L*1e-5*pow(10.,q*4./14));for(int q=1;q<24;q++)th0.push_back(L*q/24.);sort(th0.begin(),th0.end());size_t next=0;
      for(int q=0;q<n;q++){auto&z=r[o[q]];e[o[q]]=1;a+=z.dx;c+=2*z.dx*(1-z.S);tt+=z.dx*z.T;if((next<th0.size()&&a>=th0[next])||q==n-1){while(next<th0.size()&&a>=th0[next])next++;D Za=0,zz=0;for(int t=n-1;t>=0;t--){if(e[t])zz+=r[t].dx*Za;else Za+=r[t].dx;}
        D th=tt/a,zb=zz/a/a;D v=log(a*a/c);if(KAP>0)v+=10*min(0.,(th-KAP)/KAP);if(ZET>0)v+=10*min(0.,(zb-ZET)/ZET);if(v>best.v){best.v=v;best.i=i;best.q[0]=a;best.q[1]=c;best.q[2]=th;best.q[3]=zb;best.q[4]=L;}}}}
  if(MODE==1||MODE==21)for(int i=0;i<K;i++){auto&r=rec[i];sort(r.begin(),r.end(),[](const Rec&x,const Rec&y){return x.S>y.S;});D a=0,c=0,tt=0;for(auto&e:r){a+=e.dx;c+=2*e.dx*(1-e.S);tt+=e.dx*e.T;if(a>1e-7){D z=tt/a;D v=log(a*a/c);if(KAP>0)v+=10*min(0.,(z-KAP)/KAP);if(v>best.v){best.v=v;best.i=i;best.q[0]=a;best.q[1]=c;best.q[2]=z;}}}}
  if(MODE==3)for(int i=0;i<K;i++){vector<pair<D,int>> o;for(int r=0;r<K;r++)o.push_back({-d[i][r],r});sort(o.begin(),o.end());D x=0,M=0;for(auto&e:o){x+=m[e.second]*d[i][e.second];M+=m[e.second];if(x>1e-7){D v=log(x*x/M);if(v>best.v){best.v=v;best.i=i;best.q[0]=x;best.q[1]=M;}}}}
  return best;}
D lgt(D x){x=min(1-1e-6,max(1e-6,x));return log(x/(1-x));}
G build(int F,int N){G g;int f=F%10;K=N+(f==1?3:4);g.lm.assign(K,0);D eta=exp(-1-4*Un());D tot=0;for(int i=0;i<N;i++){D v0=pow(eta,2.*i/N),v1=i==N-1?0:pow(eta,2.*(i+1)/N);g.lm[i]=log(max(1e-12,v0-v1));}
  if(f==4){ // one vertex i: N host blocks, 4 partner types, 2 helpers, i
    K=N+7;g.lm.resize(K);for(int i=0;i<N;i++)g.lm[i]=-4*Un()*Un()*1.5;int H1=N+4,H2=N+5,v=N+6;for(int q=0;q<4;q++)g.lm[N+q]=-10*Un();g.lm[H1]=-18*Un();g.lm[H2]=-18*Un();g.lm[v]=-23;vector<Pl> q;
    auto len=[&]{return Un()<.6?9.:3*No();};D dens=.3+.7*Un();
    for(int h=0;h<2;h++)for(int i=0;i<N+4;i++)if(Un()<.25)q.push_back({H1+h,(int)(rng()%(N+4)),len()});
    for(int a=0;a<4;a++){vector<int> o(N);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),rng);for(int i:o)if(Un()<dens)q.push_back({N+a,i,len()});}
    if(Un()<.5)shuffle(q.begin(),q.end(),rng);
    for(int a=0;a<4;a++)for(int b=a;b<4;b++)if(Un()<.25)q.push_back({N+a,N+b,len()});
    vector<int> o(N+4);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),rng);int nq=q.size();vector<Pl> iv;for(int x:o)if(Un()<.85)iv.push_back({v,x,len()});for(int e=0;e<3;e++)iv.push_back({v,(int)(rng()%(N+4)),len()});
    if(Un()<.5)for(auto&x:iv)q.push_back(x);else {int pos=nq/3;for(auto&x:iv){pos=min<int>(q.size(),pos+rng()%4);q.insert(q.begin()+pos,x);pos++;}}g.p=q;return g;}
  if(f==5){ // counterexample to (P) followed by further plays of j and k on the hosts and on the partners
    G h=build(1+(int)(rng()%2),N);int j=K-2,k=K-1;vector<int> o(K);iota(o.begin(),o.end(),0);for(int w=0;w<2;w++){shuffle(o.begin(),o.end(),rng);for(int x:o)if(Un()<.6&&x!=(w?k:j))h.p.push_back({w?k:j,x,Un()<.6?9.:3*No()});}return h;}
  if(f==6){ // several blocks E separated by stars Z, partners prepared, small common hosts
    int B=3;K=N+2*B+3;g.lm.resize(K);for(int i=0;i<N;i++)g.lm[i]=-3*Un();D a2=-12*Un();for(int b=0;b<B;b++){g.lm[N+b]=a2-3*Un();g.lm[N+B+b]=-2-8*Un();}g.lm[N+2*B]=-20*Un();g.lm[N+2*B+1]=-20*Un();int v=K-1;g.lm[v]=-23;vector<Pl> q;
    for(int b=0;b<B;b++){if(Un()<.6)for(int i=0;i<N;i++)if(Un()<.7)q.push_back({N+b,i,Un()<.6?9.:3*No()});if(Un()<.6)q.push_back({N+b,N+B+(int)(rng()%B),Un()<.6?9.:3*No()});if(Un()<.4)q.push_back({N+b,N+(int)(rng()%B),9});}
    for(int b=0;b<B;b++){q.push_back({v,N+b,3*No()});q.push_back({v,N+B+b,Un()<.6?9.:3*No()});q.push_back({v,(int)(rng()%N),Un()<.6?9.:3*No()});}for(int b=0;b<B;b++)q.push_back({v,N+b,9});g.p=q;return g;}
  if(f==3){ // general: N blocks, 2 partners A1,A2 of j, 1 partner B of k, 2 helper vertices, j,k
    K=N+7;D e0=g.lm[0];(void)e0;g.lm.resize(K);int A1=N,A2=N+1,B=N+2,H1=N+3,H2=N+4,j=N+5,k=N+6;D eps=eta*exp(No()*.7-.5);D p=min(.3,3*(eta*eps+eps*eps));for(int x:{A1,A2,B})g.lm[x]=log(p)-2*Un();g.lm[H1]=g.lm[H2]=-23+15*Un();g.lm[j]=g.lm[k]=-23;vector<Pl> q;D xk=.2+.75*Un();
    for(int i=0;i<N;i++){q.push_back({A1,i,9});q.push_back({A2,i,9});if(Un()<.5)q.push_back({B,i,9});q.push_back({k,N-1-i,Un()<xk?9.:-9.});if(Un()<.4)q.push_back({H1,i,4*No()});if(Un()<.4)q.push_back({H2,i,4*No()});}
    for(int e=0;e<4;e++)q.push_back({H1+(int)(rng()%2),(int)(rng()%K),4*No()});q.push_back({j,A1,lgt(eps)});q.push_back({j,A2,lgt(eps)});if(Un()<.5)q.push_back({k,B,lgt(eps)});for(int e=0;e<3;e++)q.push_back({(int)(rng()%K),(int)(rng()%K),4*No()-3});g.p=q;return g;}
  int A=N,B=N+1,j=f==1?N+1:N+2,k=f==1?N+2:N+3;D eps=eta*exp(No()*.7-.5);D p=min(.3,3*(eta*eps+eps*eps));g.lm[A]=log(p);if(f==2)g.lm[B]=log(p);g.lm[j]=g.lm[k]=-23;
  vector<Pl> q;if(f==1){D xk=.2+.75*Un();for(int i=0;i<N;i++){q.push_back({A,i,9});q.push_back({k,N-1-i,Un()<xk?9.:-9.});}q.push_back({j,A,lgt(eps)});}
  else {for(int i=0;i<N;i++){q.push_back({A,i,9});}for(int i=0;i<N;i++)q.push_back({B,i,9});q.push_back({j,A,lgt(eps)});q.push_back({k,B,lgt(eps)});}
  if(F>=10){int ex=N+4;vector<int> ord(N);iota(ord.begin(),ord.end(),0);if(Un()<.5)reverse(ord.begin(),ord.end());int who=Un()<.5?j:k;for(int e=0;e<ex;e++){if(e<N)q.push_back({who,ord[e],9});else q.push_back({(int)(rng()%K),(int)(rng()%K),4*No()});}}
  g.p=q;return g;}
G mut(G g,D s,bool st){D pr=Un()<.5?.1:.4;for(D&x:g.lm)if(Un()<pr)x=max(-23.,x+2*s*No());for(auto&x:g.p)if(Un()<pr)x.t=max(-14.,min(12.,x.t+3*s*No()));int n=g.p.size();
  if(st&&Un()<.4){int a=rng()%n,b=rng()%n;Pl x=g.p[a];g.p.erase(g.p.begin()+a);g.p.insert(g.p.begin()+b,x);}if(st&&Un()<.15){int a=rng()%n;g.p[a].t=Un()<.5?9:-9;}if(st&&Un()<.1){int a=rng()%n;if(Un()<.5)g.p[a].a=rng()%K;else g.p[a].b=rng()%K;}return g;}
int main(int c,char**v){int F=atoi(v[1]),N=atoi(v[2]);MODE=atoi(v[3]);rng.seed(atoi(v[4]));D tl=atof(v[5]);if(c>6)HS=atof(v[6]);if(c>7)KAP=atof(v[7]);if(c>8)ZET=atof(v[8]);
  auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<D>(chrono::steady_clock::now()-t0).count();};vector<pair<D,G>> top;long ne=0;
  while(el()<tl){G g=build(F,N);D f=sim(g,HS).v;for(int q=0;q<30;q++){G h=build(F,N);D fh=sim(h,HS).v;if(fh>f)f=fh,g=h;}D s=.5;int fail=0;while(s>.001&&el()<tl){G h=mut(g,s,s>.02);D q=sim(h,HS).v;ne++;if(q>=f){if(q>f+1e-9)fail=0;f=q;g=h;}else fail++;if(fail>250){s*=.6;fail=0;}}top.push_back({sim(g,HS/6).v,g});}
  sort(top.begin(),top.end(),[](auto&a,auto&b){return a.first>b.first;});printf("FAM %d N %d MODE %d KAP %g ZET %g evals %ld runs %zu:",F,N,MODE,KAP,ZET,ne,top.size());for(size_t i=0;i<min<size_t>(5,top.size());i++)printf(" %.4e",top[i].first);puts("");
  G&g=top[0].second;for(D h:{HS,HS/4,HS/16}){R r=sim(g,h);printf(" h %.4g: %.6e play %d (%d,%d) q:",h,r.v,r.p,r.i,r.j);for(D x:r.q)printf(" %.5g",x);puts("");}
  sim(g,HS/4,true);printf(" m:");for(int i=0;i<K;i++)printf(" %.4g",m[i]);puts("");}
