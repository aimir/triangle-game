// Search over Maker schedules in the fluid model (beta=2), RK4 adaptive.  usage: srch K P MODE seed time [HS]
// MODE 0: sup T_j(k)+x_k+sqrt(u)-1 ; 1: (D*) sup log( a^2 / 2 int_top a (1-S*) ) ; 2: S at open pairs (needs both terms) ; 3: (D) log x_i(A)/sqrt|A|
// masses: log scale (softmax), play lengths: logistic levels, clipped at closure.
#include <bits/stdc++.h>
using namespace std; typedef double D; const int KM=12;
int K,P,MODE; D HS=.03; mt19937_64 rng; D U(){return uniform_real_distribution<D>(0,1)(rng);} D N(){return normal_distribution<D>(0,1)(rng);}
struct St{D d[KM][KM],W[KM][KM];};
struct G{vector<D> lm; vector<int>a,b; vector<D> t;};
struct R{D v=-99;int p=0,i=0,j=0;D q[8]={0};};
static D m[KM];
static inline D Sij(const St&s,int i,int j){D S=0;for(int k=0;k<K;k++)S+=m[k]*(s.d[i][k]*s.W[k][j]+s.d[j][k]*s.W[k][i]);return S;}
static void rate(const St&s,int i,int j,D g[KM][KM]){for(int a=0;a<K;a++)for(int b=0;b<K;b++)g[a][b]=0;auto add=[&](int a,int b,D x){g[a][b]-=x;if(a!=b)g[b][a]-=x;};
  if(i==j){for(int k=0;k<K;k++)add(i,k,(k==i?2:1)*2*m[i]*s.d[i][k]*s.W[i][k]);}
  else for(int k=0;k<K;k++){add(j,k,(k==j?2:1)*2*m[i]*s.d[i][k]*s.W[j][k]);add(i,k,(k==i?2:1)*2*m[j]*s.d[j][k]*s.W[i][k]);}
  add(i,j,2*(1-Sij(s,i,j)));}
static void axpy(St&t,const St&s,D g[KM][KM],D h,int i,int j){for(int a=0;a<K;a++)for(int b=0;b<K;b++){t.W[a][b]=s.W[a][b]+h*g[a][b];t.d[a][b]=s.d[a][b];}t.d[i][j]+=h;if(i!=j)t.d[j][i]=t.d[i][j];}
static void rk4(St&s,int i,int j,D h){D g1[KM][KM],g2[KM][KM],g3[KM][KM],g4[KM][KM];St t;rate(s,i,j,g1);axpy(t,s,g1,h/2,i,j);rate(t,i,j,g2);axpy(t,s,g2,h/2,i,j);rate(t,i,j,g3);axpy(t,s,g3,h,i,j);rate(t,i,j,g4);
  for(int a=0;a<K;a++)for(int b=0;b<K;b++)g1[a][b]=(g1[a][b]+2*g2[a][b]+2*g3[a][b]+g4[a][b])/6;axpy(t,s,g1,h,i,j);s=t;for(int a=0;a<K;a++)for(int b=0;b<K;b++)if(s.W[a][b]<0)s.W[a][b]=0;}
struct Rec{D dx,S,T,Q;};struct R2{D dx,sg;int r;D C[KM];};static vector<R2> r2[KM];static D Sg(const St&s,int r,int i){D z=0;for(int k=0;k<K;k++)z+=m[k]*s.d[r][k]*(1-s.W[k][i]);return z;}
static void pushr2(const St&s,int i,int r,D dx){R2 q;q.dx=dx;q.r=r;q.sg=Sg(s,r,i);for(int k=0;k<K;k++)q.C[k]=1-s.W[r][k];r2[i].push_back(q);}static D Qi(const St&s,int i){D x=0,Uu=0;for(int k=0;k<K;k++)x+=m[k]*s.d[i][k],Uu+=m[k]*s.W[i][k];return max(0.,(1-x)*(1-x)-Uu);}static D KAP=0;static inline D Tij(const St&s,int i,int j){D S=0;for(int k=0;k<K;k++)S+=m[k]*s.d[i][k]*s.W[k][j];return S;}
static void evalP(const St&s,int p,R&b){D x[KM];for(int j=0;j<K;j++){x[j]=0;for(int r=0;r<K;r++)x[j]+=m[r]*s.d[j][r];}
  for(int j=0;j<K;j++)for(int k=0;k<K;k++){if(s.W[j][k]<1e-6)continue;D T=0,u=0,T2=0;for(int r=0;r<K;r++){T+=m[r]*s.d[j][r]*s.W[r][k];T2+=m[r]*s.d[k][r]*s.W[r][j];u+=m[r]*s.W[r][j]*s.W[r][k];}
    D v; if(MODE==0)v=T+x[k]+sqrt(u)-1; else if(MODE==16){v=T+T2-1;D z=min(T,T2);if(z<KAP)v=-1+z;}else if(MODE==14){if(u<1e-9)continue;v=1-(1-T-x[k])/sqrt(u);}else if(MODE==15){v=T+T2+sqrt(u)-1;}else if(MODE==7||MODE==8){D Uk=0;for(int r=0;r<K;r++)Uk+=m[r]*s.W[r][k];D Q=max(0.,(1-x[k])*(1-x[k])-Uk);v=T+x[k]+sqrt(u+Q)-sqrt(Q)-1;if(MODE==8)v=T<KAP?-9+T:v/T;}else {v=T+T2-1;}
    if(v>b.v){b.v=v;b.p=p;b.i=j;b.j=k;D q[8]={T,x[k],u,x[j],T2,s.W[j][k]};memcpy(b.q,q,sizeof q);}}}
static vector<St> snap;static vector<int> snp;
R sim(const G&g,D hs,bool pr=false){snap.clear();snp.clear();for(int i=0;i<K;i++)r2[i].clear();D mx=-1e9;for(D x:g.lm)mx=max(mx,x);D z=0;for(int i=0;i<K;i++){m[i]=exp(g.lm[i]-mx);z+=m[i];}for(int i=0;i<K;i++)m[i]/=z;
  St s;for(int i=0;i<K;i++)for(int j=0;j<K;j++)s.d[i][j]=0,s.W[i][j]=1;R b;static vector<Rec> rec[KM];for(int i=0;i<K;i++)rec[i].clear();
  for(int p=0;p<P;p++){int i=g.a[p],j=g.b[p];D M=max(m[i],m[j]);D tot=1/(1+exp(-g.t[p]))/M,done=0;int n=0;
    while(done<tot*(1-1e-12)&&n<20000){D S=Sij(s,i,j);if(s.W[i][j]<=1e-10)break;if(S>=1){if(MODE==2){b.v=S-1+1;b.p=p;b.i=i;b.j=j;}break;}
      D dm=0;for(int k=0;k<K;k++)dm=max({dm,m[i]*s.d[i][k],m[j]*s.d[j][k]});D h=min({tot-done,hs/M,hs/(dm+1e-300)});D fr=2*(1-S);D lim=s.W[i][j]/fr;bool last=false;if(h>.5*lim){if(s.W[i][j]<1e-7){h=min(h,lim);last=true;}else h=min(h,.5*lim);}
      D Ta=0,Tb=0;D Qa=0,Qb=0;if(MODE==5){Qa=Qi(s,i);Qb=Qi(s,j);}if(MODE==1||MODE==5||MODE==6){Ta=Tij(s,j,i);Tb=Tij(s,i,j);}
      if(MODE==12||MODE==13){pushr2(s,i,j,h*m[j]);if(i!=j)pushr2(s,j,i,h*m[i]);}
      if((MODE==9||MODE==10||MODE==11)&&n%5==0){snap.push_back(s);snp.push_back(p);}
      rk4(s,i,j,h);if(MODE==1||MODE==5||MODE==6){if(MODE==6){Qa=Qi(s,i);Qb=Qi(s,j);}D S2=(S+Sij(s,i,j))/2;Ta=(Ta+Tij(s,j,i))/2;Tb=(Tb+Tij(s,i,j))/2;rec[i].push_back({h*m[j],S2,Ta,Qa});if(i!=j)rec[j].push_back({h*m[i],S2,Tb,Qb});}if(last)s.W[i][j]=s.W[j][i]=0;done+=h;n++;if((MODE==0||MODE==2||MODE==7||MODE==8||MODE==14||MODE==15||MODE==16)&&(n%4==0))evalP(s,p,b);}
    if(MODE==0||MODE==2||MODE==7||MODE==8||MODE==14||MODE==15||MODE==16)evalP(s,p,b);
    if(pr){printf(" (%d,%d) lev %.5g %s| x:",i,j,done*M,s.W[i][j]<=1e-10?"closed ":"");for(int a=0;a<K;a++){D x=0;for(int k=0;k<K;k++)x+=m[k]*s.d[a][k];printf(" %.4g",x);}puts("");}}
  if(pr){puts(" W:");for(int a=0;a<K;a++){for(int c=0;c<K;c++)printf(" %.4f",s.W[a][c]);puts("");}}
  if(MODE==1)for(int i=0;i<K;i++){auto&r=rec[i];sort(r.begin(),r.end(),[](const Rec&x,const Rec&y){return x.S>y.S;});D a=0,c=0,tt=0;for(auto&e:r){a+=e.dx;c+=2*e.dx*(1-e.S);tt+=e.dx*e.T;if(a>1e-7){D v=log(a*a/c)+10*min(0.,(tt/a-KAP)/(KAP+1e-30));if(v>b.v){b.v=v;b.i=i;b.q[0]=a;b.q[1]=c;b.q[2]=tt/a;}}}}
  if(MODE==9||MODE==10||MODE==11){for(size_t c=0;c<snap.size();c++){const St&o=snap[c];for(int i=0;i<K;i++)for(int r=0;r<K;r++){if(o.W[i][r]<1e-6)continue;D th=0,x=0,rho=0,tau=0;for(int k=0;k<K;k++){th+=m[k]*o.d[r][k]*o.W[k][i];x+=m[k]*o.d[i][k];rho+=m[k]*(s.d[i][k]-o.d[i][k])*o.W[k][r];tau+=m[k]*o.d[i][k]*o.W[k][r];}
      D v=th+x+rho-1;if(MODE==10)v=min(v,th-KAP);if(MODE==11)v=min(v,min(th,x)-KAP);if(v>b.v){b.v=v;b.p=snp[c];b.i=i;b.j=r;D q[8]={th,x,rho,tau,(D)c,o.W[i][r]};memcpy(b.q,q,sizeof q);}}}}
  if(MODE==12||MODE==13)for(int i=0;i<K;i++){auto&r=r2[i];int n=r.size();if(!n)continue;for(int st=0;st<3;st++){vector<D> e(n,1.),g(n);if(st==1)for(int t=0;t<n;t++)e[t]=r[t].sg<.5;if(st==2)for(int t=0;t<n;t++)e[t]=r[t].sg>.02;
     for(int it=0;it<4;it++){D L=0,Gg=0,a=0;D f[KM]={0};for(int t=n-1;t>=0;t--){D z=0;for(int k=0;k<K;k++)z+=r[t].C[k]*f[k];z+=.5*r[t].C[r[t].r]*e[t]*r[t].dx;g[t]=z-r[t].sg;Gg+=e[t]*r[t].dx*z;L+=e[t]*r[t].dx*r[t].sg;a+=e[t]*r[t].dx;f[r[t].r]+=e[t]*r[t].dx;}
       D v=MODE==12?Gg-L:(L>KAP?log(Gg/L):-9+L);if(v>b.v){b.v=v;b.i=i;b.j=st*10+it;b.q[0]=Gg;b.q[1]=L;b.q[2]=a;}
       D h[KM]={0};for(int t=0;t<n;t++){for(int k=0;k<K;k++)g[t]+=0;g[t]+=h[r[t].r];for(int k=0;k<K;k++)h[k]+=e[t]*r[t].dx*r[t].C[k];}
       bool ch=false;for(int t=0;t<n;t++){D q=g[t]>0;if(q!=e[t])ch=true;e[t]=q;}if(!ch)break;}}}
  if(MODE==5||MODE==6)for(int i=0;i<K;i++){auto r0=rec[i];int n=r0.size();if(!n)continue;int st=max(1,n/25);for(int c0=0;c0<n;c0+=st){int c=c0;vector<Rec> r;D Q;if(MODE==5){Q=r0[c].Q;r.assign(r0.begin()+c,r0.end());}else{c=n-1-c0;Q=r0[c].Q;r.assign(r0.begin(),r0.begin()+c+1);}
    sort(r.begin(),r.end(),[](const Rec&x,const Rec&y){return x.S>y.S;});D a=0,cc=0,tt=0;for(auto&e:r){a+=e.dx;cc+=2*e.dx*(1-e.S);tt+=e.dx*e.T;if(a>1e-7){D v=log((a*a+2*a*sqrt(Q))/cc)+10*min(0.,(tt/a-KAP)/(KAP+1e-30));if(v>b.v){b.v=v;b.i=i;b.q[0]=a;b.q[1]=cc;b.q[2]=tt/a;b.q[3]=Q;b.j=c;}}}}}
  if(MODE==3||MODE==4)for(int i=0;i<K;i++)for(int A=1;A<(1<<K);A++){D x=0,M=0,uu=0;for(int r=0;r<K;r++)if(A>>r&1)x+=m[r]*s.d[i][r],M+=m[r],uu+=m[r]*s.W[i][r];if(x>1e-7&&(MODE==3||uu>KAP*M)){D v=MODE==3?log(x*x/M):(x+sqrt(uu))/sqrt(M)-1;if(v>b.v){b.v=v;b.i=i;b.j=A;b.q[0]=x;b.q[1]=M;}}}
  return b;}
G rnd(){G g;for(int i=0;i<K;i++)g.lm.push_back(i==0?0:-12*U());for(int p=0;p<P;p++){int a=rng()%K,b=rng()%K;if(U()<.8)while(b==a)b=rng()%K;g.a.push_back(a);g.b.push_back(b);g.t.push_back(U()<.4?6.:3*N());}return g;}
G seeded(){G g=rnd();if(K<5||P<4)return g;D e=exp(-2-3*U());D p=2.5*e*e;int nR=1; g.lm[0]=0;g.lm[1]=g.lm[2]=log(p);g.lm[3]=g.lm[4]=-20;
  int A[4][2]={{1,0},{2,0},{3,1},{4,2}};D l[4]={5,5,log(e),log(e)};int off=U()<.5?0:P-4;for(int q=0;q<4;q++){g.a[off+q]=A[q][0];g.b[off+q]=A[q][1];g.t[off+q]=l[q];}return g;}
G mut(G g,D s,bool st){for(D&x:g.lm)if(U()<.4)x=max(-23.,min(0.,x+3*s*N()));for(D&x:g.t)if(U()<.4)x=max(-14.,min(12.,x+3*s*N()));
  if(st&&U()<.3){int p=rng()%P;if(U()<.5)g.a[p]=rng()%K;else g.b[p]=rng()%K;}if(st&&U()<.15){int p=rng()%P,q=rng()%P;swap(g.a[p],g.a[q]);swap(g.b[p],g.b[q]);swap(g.t[p],g.t[q]);}return g;}
void pg(const G&g){printf("  G m:");D z=0;for(D x:g.lm)z+=exp(x);for(D x:g.lm)printf(" %.4g",exp(x)/z);printf(" plays:");for(int p=0;p<P;p++)printf(" (%d,%d,%.4g)",g.a[p],g.b[p],1/(1+exp(-g.t[p])));puts("");}
int main(int c,char**v){K=atoi(v[1]);P=atoi(v[2]);MODE=atoi(v[3]);rng.seed(atoi(v[4]));D tl=atof(v[5]);if(c>6)HS=atof(v[6]);D sd=c>7?atof(v[7]):0;if(c>8)KAP=atof(v[8]);
  auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<D>(chrono::steady_clock::now()-t0).count();};vector<pair<D,G>>top;long ev=0;
  while(el()<tl){G g=U()<sd?seeded():rnd();D f=sim(g,HS).v,s=.6;int fail=0;while(s>.0005&&el()<tl){G h=mut(g,s,s>.03);D q=sim(h,HS).v;ev++;if(q>=f){if(q>f+1e-9)fail=0;f=q;g=h;}else fail++;if(fail>150){s*=.6;fail=0;}}top.push_back({sim(g,HS/8).v,g});}
  sort(top.begin(),top.end(),[](auto&a,auto&b){return a.first>b.first;});printf("MODE %d K %d P %d seed %s evals %ld runs %zu:",MODE,K,P,v[4],ev,top.size());for(int i=0;i<(int)min<size_t>(6,top.size());i++)printf(" %.3e",top[i].first);puts("");
  G&g=top[0].second;for(D h:{HS,HS/4,HS/16}){R r=sim(g,h,h<HS/10);printf(" h %.4g: %.8e play %d (%d,%d) q:",h,r.v,r.p,r.i,r.j);for(D x:r.q)printf(" %.6g",x);puts("");}pg(g);}
