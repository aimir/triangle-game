// RK2 integrator, type kernels; tests barrier inequalities for Phi_jk = S_jk + sqrt(u_jk).
#include <bits/stdc++.h>
using namespace std; typedef double D; static const int KM=10; int K,P,MODE; D MM=2e-3,BT=2,WMIN=.005,C=0,HS=.03; mt19937_64 rng;
D U(){return uniform_real_distribution<D>(0,1)(rng);} D N(){return normal_distribution<D>(0,1)(rng);}
struct G{vector<D> m;vector<int>a,b;vector<D>u;}; struct R{D v;int p,i,j,l;D q[10];}; struct St{D d[KM][KM],W[KM][KM];};
D Sij(const St&s,const D*m,int i,int j){D S=0;for(int k=0;k<K;k++)S+=m[k]*(s.d[i][k]*s.W[k][j]+s.d[j][k]*s.W[k][i]);return S;}
void rate(const St&s,const D*m,int i,int j,D g[KM][KM]){ // dW per unit d_ij
  for(int a=0;a<K;a++)for(int b=0;b<K;b++)g[a][b]=0;
  D fr=BT*(1-Sij(s,m,i,j)); auto add=[&](int a,int b,D x){g[a][b]-=x;if(a!=b)g[b][a]-=x;};
  if(i==j){for(int k=0;k<K;k++)add(i,k,(k==i?2:1)*BT*m[i]*s.d[i][k]*s.W[i][k]);}
  else for(int k=0;k<K;k++){add(j,k,(k==j?2:1)*BT*m[i]*s.d[i][k]*s.W[j][k]);add(i,k,(k==i?2:1)*BT*m[j]*s.d[j][k]*s.W[i][k]);}
  add(i,j,fr);}
void step(St&s,const D*m,int i,int j,D h){D g[KM][KM];rate(s,m,i,j,g);St t=s;for(int a=0;a<K;a++)for(int b=0;b<K;b++)t.W[a][b]=max(0.,s.W[a][b]+g[a][b]*h/2);t.d[i][j]+=h/2;if(i!=j)t.d[j][i]=t.d[i][j];
  rate(t,m,i,j,g);for(int a=0;a<K;a++)for(int b=0;b<K;b++)s.W[a][b]=max(0.,s.W[a][b]+g[a][b]*h);s.d[i][j]+=h;if(i!=j)s.d[j][i]=s.d[i][j];}
void eval(const St&s,const D*m,int p,R&best){
  for(int j=0;j<K;j++)for(int k=0;k<K;k++){if(s.W[j][k]<WMIN)continue;D a=0,b=0,u=0,Uj=0,Uk=0,xj=0,xk=0;
    for(int r=0;r<K;r++){a+=m[r]*s.d[j][r]*s.W[r][k];b+=m[r]*s.d[k][r]*s.W[r][j];u+=m[r]*s.W[r][j]*s.W[r][k];Uj+=m[r]*s.W[r][j];Uk+=m[r]*s.W[r][k];xj+=m[r]*s.d[j][r];xk+=m[r]*s.d[k][r];}
    D S=a+b,v=-9;int bl=-1; if(MODE==50)v=S+sqrt(u); if(MODE==54){v=(a<C||b<C)?-1+min(a,0.05)+min(b,0.05):(S+sqrt(u)-1)/(a*b);} if(MODE==55){v=(a<C||b<C)?-1+min(a,0.05)+min(b,0.05):S*S+u;} if(MODE==56){v=(a<C||b<C)?-1+min(a,0.05)+min(b,0.05):S;} if(MODE==60)v=1-(1-a)*(1-a)-(1-b)*(1-b); if(MODE==61){v=(a<C||b<C)?-1+min(a,0.05)+min(b,0.05):(1-(1-a)*(1-a)-(1-b)*(1-b))/(a*b);} if(MODE==57)v=a+sqrt(u)+xk; if(MODE==58)v=(a<C||xk<C)?-1+min(a,0.05)+min(xk,0.05):(a+sqrt(u)+xk-1)/(a*xk); if(MODE==62){D z=(a<C||xk<C)?-1:0;v=z<0?-1+min(a,0.05)+min(xk,0.05):(a+sqrt(u)+xk-1)*1000;} if(MODE==59)v=xj+xk+sqrt(u); if(MODE==52)v=1+a+sqrt(u)-sqrt(Uk);
    if(MODE==53){for(int A=1;A<(1<<K);A++){D x=0,uu=0,M=0;for(int r=0;r<K;r++)if(A>>r&1){x+=m[r]*s.d[j][r];uu+=m[r]*s.W[j][r];M+=m[r];}D z=1+x+sqrt(uu)-sqrt(M);if(z>v){v=z;bl=A;}}}
    if(MODE==51){D sl=1-S-sqrt(u);for(int l=0;l<K;l++){D w=s.W[l][k];if(s.W[l][j]<WMIN||w<WMIN)continue;D Sj=0,Tl=0,Pp=0;
        for(int r=0;r<K;r++){Sj+=m[r]*(s.d[j][r]*s.W[r][l]+s.d[l][r]*s.W[r][j]);Tl+=m[r]*s.d[l][r]*s.W[r][j]*s.W[r][k];Pp+=m[r]*s.d[l][r]*s.d[k][r]*s.W[r][j];}
        D dP=w-2*s.d[k][l]*(1-Sj)-2*Pp-((1-Sj)*w+Tl)/sqrt(u);D z=dP-C*sl;if(z>v){v=z;bl=l;}}}
    if(v>best.v){best.v=v;best.p=p;best.i=j;best.j=k;best.l=bl;D q[10]={a,b,Uj,Uk,xj,xk,u,s.W[j][k],1-S-sqrt(u),0};memcpy(best.q,q,sizeof q);}}}
R sim(const G&g,D hs,bool pr=false){St s;for(int i=0;i<K;i++)for(int j=0;j<K;j++)s.d[i][j]=0,s.W[i][j]=1;R b;b.v=-99;b.p=b.i=b.j=b.l=0;const D*m=g.m.data();
  for(int p=0;p<P;p++){int i=g.a[p],j=g.b[p];D tot=g.u[p]/max(m[i],m[j]);int n=0,lim=(int)(200/hs);D done=0;
    while(done<tot-1e-12&&n<lim){D S=Sij(s,m,i,j);if(s.W[i][j]<=1e-6||S>=1)break;
      // step: density step hs*W-limited and level step limited
      D h=min({tot-done,hs,hs*.7/max(m[i],m[j])});if(BT*(1-S)*h>.3*s.W[i][j])h=max(.3*s.W[i][j]/(BT*(1-S)),1e-5);
      step(s,m,i,j,h);done+=h;n++;if(n%3==0||done>=tot-1e-12||s.W[i][j]<.05)eval(s,m,p,b);}
    if(pr){printf(" after (%d,%d) u=%.3f: x=",i,j,g.u[p]);for(int a=0;a<K;a++){D x=0;for(int k=0;k<K;k++)x+=m[k]*s.d[a][k];printf("%.3f ",x);}printf(" W=");for(int a=0;a<K;a++){for(int c=0;c<=a;c++)printf("%.3f ",s.W[a][c]);printf("| ");}puts("");}}
  return b;}
G rnd(){G g;g.m.resize(K);D s=0;for(auto&x:g.m){x=exp(1.5*N());s+=x;}for(auto&x:g.m)x/=s;for(int p=0;p<P;p++){g.a.push_back(rng()%K);g.b.push_back(rng()%K);g.u.push_back(U()*.7);}return g;}
G mut(G g,D s,bool st){D t=0;for(auto&x:g.m){x*=exp(s*N());x=max(x,MM);t+=x;}for(auto&x:g.m)x/=t;for(auto&x:g.u)x=min(1.,max(0.,x+s*.4*N()));
  if(st&&U()<.3){int p=rng()%P;if(U()<.5)g.a[p]=rng()%K;else g.b[p]=rng()%K;}if(st&&U()<.1){int p=rng()%P,q=rng()%P;swap(g.a[p],g.a[q]);swap(g.b[p],g.b[q]);swap(g.u[p],g.u[q]);}return g;}
G seeded(){G g=rnd();D x=exp(-1-3*U()),eta=x*x*(8+20*U());if(K<5||P<4)return g;if(eta>.4)eta=.4;for(auto&t:g.m)t=2e-3;g.m[1]=g.m[2]=eta;g.m[0]=1;D s=0;for(D t:g.m)s+=t;for(D&t:g.m)t/=s;
  int o=P-4;int A[4][2]={{1,0},{2,0},{3,1},{4,2}};D lv=1-sqrt(2*eta);D uu[4]={lv,lv,x,x};for(int q=0;q<4;q++){g.a[q]=A[q][0];g.b[q]=A[q][1];g.u[q]=max(0.,uu[q]);}for(int q=4;q<P;q++)g.u[q]*=.2;return g;}
int main(int c,char**v){int seedfam=c>8?atoi(v[8]):0;if(c>9)MM=atof(v[9]);if(c>10)HS=atof(v[10]);K=atoi(v[1]);P=atoi(v[2]);MODE=atoi(v[3]);rng.seed(atoi(v[4]));D tl=atof(v[5]);if(c>6)C=atof(v[6]);if(c>7)WMIN=atof(v[7]);
  auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<D>(chrono::steady_clock::now()-t0).count();};vector<pair<D,G>>top;long ev=0;
  while(el()<tl){G g=(seedfam&&U()<.7)?seeded():rnd();D f=sim(g,HS).v,s=.5;int fail=0;while(s>.004&&el()<tl){G h=mut(g,s,s>.05);D q=sim(h,HS).v;ev++;if(q>=f){if(q>f+1e-6)fail=0;f=q;g=h;}else fail++;if(fail>120){s*=.6;fail=0;}}top.push_back({sim(g,HS/8).v,g});}
  sort(top.begin(),top.end(),[](auto&a,auto&b){return a.first>b.first;});printf("MODE %d C %.1f K %d P %d evals %ld runs %zu:",MODE,C,K,P,ev,top.size());for(int i=0;i<(int)min<size_t>(6,top.size());i++)printf(" %.5f",top[i].first);puts("");
  G&g=top[0].second;R r=sim(g,HS/40,true);printf(" best %.6f phase %d pair (%d,%d) l/A %d: Tj(k) %.3f Tk(j) %.3f Uj %.4f Uk %.4f xj %.3f xk %.3f u %.4f W %.3f slack %.5f m:",r.v,r.p,r.i,r.j,r.l,r.q[0],r.q[1],r.q[2],r.q[3],r.q[4],r.q[5],r.q[6],r.q[7],r.q[8]);for(D x:g.m)printf(" %.4f",x);puts("");}
