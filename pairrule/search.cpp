// Natural credit model: H_ij = share of pairs that are really open, D = Maker densities.
// Play ab by dD: threats close H_kb by factor exp(-beta m_a D_ak dD) (all k), H_ka by exp(-beta m_b D_bk dD); free claims beta(1-S')dD, S' = DH+HD at ab.
// Rule: all free claims on the played pair.  F = same without the threat factors.  MODE 0: Maker wins if S'(H)>1 at an open pair; 1: S(F)>1; 2: no credit at all (budget 1-S(F), H=F).
#include <bits/stdc++.h>
using namespace std;typedef double db;const int KM=9;int MODE=0,OBJ=0,bi,bj;double bS,bW,bH;db be=2.02;
struct Plan{int K;vector<db>m;vector<array<db,3>>p;};
struct St{int K;db m[KM],D[KM][KM],H[KM][KM],F[KM][KM];};
static inline db Sx(const St&s,const db X[KM][KM],int a,int b){db t=0;for(int k=0;k<s.K;k++)t+=s.m[k]*(s.D[a][k]*X[k][b]+s.D[b][k]*X[k][a]);return t;}
db run(const Plan&P,db h,bool pr=false){St s;s.K=P.K;int K=P.K;for(int i=0;i<K;i++){s.m[i]=P.m[i];for(int j=0;j<K;j++)s.D[i][j]=0,s.H[i][j]=s.F[i][j]=1;}db best=OBJ?-9:0;const db op=1e-3;
 for(auto&q:P.p){int A=(int)q[0],B=(int)q[1];db amt=q[2];db mA=0,mB=0;bool L[KM][KM]={};for(int i=0;i<K;i++){if(A>>i&1)mA+=s.m[i];if(B>>i&1)mB+=s.m[i];for(int j=0;j<K;j++)if(((A>>i&1)&&(B>>j&1))||((A>>j&1)&&(B>>i&1)))L[i][j]=true;}
  db tot=amt/max(mA,mB);db left=tot;db big=0;while(left>1e-12){bool any=false;db dd=min(left,min(h/max(mA,mB),h*1.0));
   db S[KM][KM],f[KM][KM]={},c[KM][KM]={};for(int i=0;i<K;i++)for(int j=i;j<K;j++)if(L[i][j]&&s.F[i][j]>op){any=true;db a=Sx(s,s.H,i,j),b=Sx(s,s.F,i,j);db w=MODE==0?a:b;if(w>big)big=w;S[i][j]=S[j][i]=MODE==2?b:a;c[i][j]=c[j][i]=1;}
   if(!any)break;
   if(MODE<2)for(int a=0;a<K;a++)for(int b=0;b<K;b++)if(c[a][b])for(int k=0;k<K;k++){db t=be*s.m[a]*s.D[a][k]*dd;f[k][b]+=t;f[b][k]+=t;}
   for(int a=0;a<K;a++)for(int b=0;b<K;b++)if(c[a][b]){db g=be*max(0.,1-S[a][b])*dd;db nh=max(0.,s.H[a][b]-g);s.F[a][b]=s.H[a][b]>1e-9?s.F[a][b]*nh/s.H[a][b]:0;s.H[a][b]=nh;s.D[a][b]+=dd;}
   if(MODE<2){for(int a=0;a<K;a++)for(int b=0;b<K;b++)s.H[a][b]*=exp(-f[a][b]);}else memcpy(s.H,s.F,sizeof s.F);
   left-=dd;}
  if(OBJ){db z2=1-2/be;big=-9;for(int i=0;i<K;i++)for(int j=i;j<K;j++){if(OBJ==1&&s.H[i][j]<=op)continue;db S=Sx(s,s.H,i,j),W=0;for(int k=0;k<K;k++)W+=s.m[k]*s.H[i][k]*s.H[j][k];db v=W-be/2*((1-S)*(1-S)-z2);if(S>1)v=W+be/2*z2;if(v>big)big=v,bi=i,bj=j,bS=S,bW=W,bH=s.H[i][j];}}
  best=max(best,big);if(pr&&OBJ)printf("worst pair %d%d S %.3f W %.4f H %.3f | ",bi,bj,bS,bW,bH);if(pr){printf("%x x %x %.3f max S %.4f x",A,B,amt,big);for(int i=0;i<K;i++){db x=0;for(int k=0;k<K;k++)x+=s.m[k]*s.D[i][k];printf(" %.2f",x);}printf(" w");for(int i=0;i<K;i++){db x=0;for(int k=0;k<K;k++)x+=s.m[k]*s.H[i][k];printf(" %.2f",x);}puts("");}}
 return best;}
int main(int c,char**v){be=atof(v[1]);MODE=atoi(v[2]);if(getenv("OBJ"))OBJ=atoi(getenv("OBJ"));db sec=atof(v[3]);if(sec<=0){ifstream f(v[4]);Plan P;f>>P.K;P.m.resize(P.K);for(db&x:P.m)f>>x;string a,b;db q;while(f>>a>>b>>q)P.p.push_back({(db)stoul(a,0,16),(db)stoul(b,0,16),q});for(db h:{.01,.0025,.0005})printf("h %.4f max S %.4f\n",h,run(P,h));run(P,.0025,true);return 0;}
 int seed=atoi(v[4]),K2=atoi(v[5]);db h=.01;mt19937 g(seed);auto U=[&]{return uniform_real_distribution<db>(0,1)(g);};auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<db>(chrono::steady_clock::now()-t0).count();};
 auto norm=[&](Plan&P){db s=0;for(db&x:P.m)x=max(x,1e-4),s+=x;for(db&x:P.m)x/=s;};auto rs=[&](int K){int A=0;while(!A){db p=U()<.7?1.2/K:.5;for(int i=0;i<K;i++)if(U()<p)A|=1<<i;}return A;};
 auto rnd=[&]{Plan P;P.K=2+g()%(K2-1);for(int i=0;i<P.K;i++)P.m.push_back(pow(U(),U()<.5?1:5)+1e-4);norm(P);int n=1+g()%5;for(int i=0;i<n;i++)P.p.push_back({(db)rs(P.K),(db)rs(P.K),.02+U()*.9});return P;};
 auto mut=[&](Plan P){int n=1+(U()<.4);while(n--){db r=U();if(r<.3){int i=g()%P.K;P.m[i]*=exp((U()-.5)*(U()<.3?3:.4));norm(P);}else if(r<.62){int i=g()%P.p.size();P.p[i][2]=min(1.5,max(.005,P.p[i][2]*exp((U()-.5)*(U()<.3?2:.3))));}else if(r<.74){int i=g()%P.p.size();P.p[i][g()%2]=rs(P.K);}else if(r<.86&&P.p.size()<10){array<db,3>q={(db)rs(P.K),(db)rs(P.K),.02+U()*.5};P.p.insert(P.p.begin()+g()%(P.p.size()+1),q);}else if(r<.93&&P.p.size()>1)P.p.erase(P.p.begin()+g()%P.p.size());else if(P.K<K2){int i=g()%P.K;int b=P.K;db z=.2+.6*U();P.m.push_back(P.m[i]*z);P.m[i]*=1-z;for(auto&q:P.p)for(int e=0;e<2;e++)if(((int)q[e]>>i&1)&&U()<.8)q[e]=(int)q[e]|(1<<b);P.K++;norm(P);}}return P;};
 db glob=-9;long ne=0;int rst=0;Plan G;while(el()<sec){Plan P=rnd();db f=run(P,h);for(int i=0;i<15;i++){Plan Q=rnd();db e=run(Q,h);ne++;if(e>f)f=e,P=Q;}int fail=0;while(fail<250&&el()<sec){Plan Q=mut(P);db e=run(Q,h);ne++;if(e>=f-1e-9){if(e>f+1e-6)fail=0;else fail++;f=max(e,f);P=Q;}else fail++;}rst++;db f2=run(P,h/5);if(f2>glob){glob=f2;G=P;}}
 printf("beta %.3f mode %d seed %d restarts %d evals %ld best max S (fine step) %.4f\n",be,MODE,seed,rst,ne,glob);if(c>6){ofstream o(v[6]);o<<G.K;for(db x:G.m)o<<" "<<x;o<<"\n";for(auto&q:G.p)o<<hex<<(int)q[0]<<" "<<(int)q[1]<<dec<<" "<<q[2]<<"\n";}}
