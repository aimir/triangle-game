// maximise functionals of the pure-local dynamics (beta=2) over Maker schedules
#include <bits/stdc++.h>
using namespace std; typedef double D; static const int KM=12; int K,P,MODE; D DS=.02,BT=2,WMIN=.02,XM=1; mt19937_64 rng;
D U(){return uniform_real_distribution<D>(0,1)(rng);} D N(){return normal_distribution<D>(0,1)(rng);}
struct G{vector<D> m;vector<int>a,b;vector<D>u;}; struct R{D v;int p,i,j;D q[8];};
struct St{D d[KM][KM],W[KM][KM];};
void step(St&s,const D*m,int i,int j,D h){auto&d=s.d;auto&W=s.W;D S=0;for(int k=0;k<K;k++)S+=m[k]*(d[i][k]*W[k][j]+d[j][k]*W[k][i]);
  D g[KM][KM];for(int k=0;k<K;k++){} D gi[KM],gj[KM];
  for(int k=0;k<K;k++){gj[k]=BT*m[i]*d[i][k]*h;gi[k]=BT*m[j]*d[j][k]*h;} // log-rate for (j,k) and (i,k)
  D fr=BT*(1-S)*h;
  if(i==j){for(int k=0;k<K;k++){D r=exp(-gi[k]*(k==i?2:1));W[i][k]*=r;if(k!=i)W[k][i]=W[i][k];}}
  else{for(int k=0;k<K;k++){if(k!=i&&k!=j){W[j][k]*=exp(-gj[k]);W[k][j]=W[j][k];W[i][k]*=exp(-gi[k]);W[k][i]=W[i][k];}}
    W[j][j]*=exp(-2*gj[j]);W[i][i]*=exp(-2*gi[i]);D r=exp(-gj[i]-gi[j]);W[i][j]*=r;W[j][i]=W[i][j];}
  W[i][j]=max(0.,W[i][j]-fr);W[j][i]=W[i][j];d[i][j]+=h;if(i!=j)d[j][i]=d[i][j];}
void eval(const St&s,const D*m,int p,R&best){
  for(int i=0;i<K;i++)for(int j=0;j<K;j++){ if(s.W[i][j]<WMIN)continue; D a=0,b=0,Ui=0,Uj=0,xi=0,xj=0,Q=0,Kii=0;
    for(int k=0;k<K;k++){a+=m[k]*s.d[i][k]*s.W[k][j];b+=m[k]*s.d[j][k]*s.W[k][i];Ui+=m[k]*s.W[k][i];Uj+=m[k]*s.W[k][j];xi+=m[k]*s.d[i][k];xj+=m[k]*s.d[j][k];Q+=m[k]*s.d[i][k]*s.d[i][k]*s.W[k][j];Kii+=m[k]*s.d[i][k]*s.d[i][k];}
    D v=0; if(MODE==0)v=b/sqrt(Ui); // lemma L
    if(MODE==1){ // densest set for j
      vector<pair<D,D>> z;for(int k=0;k<K;k++)z.push_back({s.d[j][k],m[k]});sort(z.rbegin(),z.rend());D X=0,A=0;for(auto&q:z){X+=q.first*q.second;A+=q.second;v=max(v,X/sqrt(A));}}
    if(MODE==2)v=a+b; if(MODE==3)v=Q; if(MODE==4)v=min(a/sqrt(Uj),b/sqrt(Ui)); if(MODE==5)v=b/Ui; if(MODE==6)v=b/(1-xi);if(MODE==7)v=Ui/((1-xi)*(1-xi));if(MODE==8)v=a+sqrt(Ui);if(MODE==9)v=min(a,b);
    D ujk=0;for(int k=0;k<K;k++)ujk+=m[k]*s.W[k][i]*s.W[k][j];
    if(MODE==10)v=a+b+sqrt(ujk);
    if(MODE==11)v=b*b*(2-xj)/(Ui*max(xj,1e-9));
    if(MODE==12)v=a+b+min(sqrt(Ui),sqrt(Uj));
    if(MODE==13)v=(a*a/Uj+b*b/Ui);
    if(MODE==14)v=a/sqrt(Uj)+b/sqrt(Ui);
    if(MODE==15)v=(a+b)/(xi+xj-xi*xj+1e-12);
    if(MODE==16)v=(a+b)/(max(xi,xj)+1e-12)*(max(xi,xj)>.05);
    if(MODE==17){v=1;for(int k=0;k<K;k++)v=v; D c=0;for(int k=0;k<K;k++)c+=m[k]*s.W[k][i]*(1-s.W[k][j]);v=(b+sqrt(max(0.,Uj)))-sqrt(Uj+c)+1;}
    
    if(MODE==40||MODE==41||MODE==42){ // pair (j,k)->(i,j) here: star i, partner j; third l: open to i; needs W_lj>0
      D Dq=MODE==40?sqrt(ujk):1-a-b; v=-9; for(int l=0;l<K;l++){ D w=s.W[l][j]; if(s.W[l][i]<WMIN||w<WMIN)continue; D Sil=0,Tl=0,Pp=0;
        for(int r=0;r<K;r++){Sil+=m[r]*(s.d[i][r]*s.W[r][l]+s.d[l][r]*s.W[r][i]);Tl+=m[r]*s.d[l][r]*s.W[r][i]*s.W[r][j];Pp+=m[r]*s.d[l][r]*s.d[j][r]*s.W[r][i];}
        D del=(1-Sil)*(w+2*Dq*s.d[j][l])+Tl+2*Dq*Pp-w*Dq; v=max(v,1-del/w);}}
    if(MODE==43){D m1=1;for(int k=0;k<K;k++)m1=min(m1,1.);v=(a+sqrt(ujk))/sqrt(Uj);}
    if(MODE==21)v=1+a+sqrt(ujk)-sqrt(Uj); if(MODE==22)v=(a+b+sqrt(ujk)-1)/(a*b+1e-3); if(MODE==23)v=max(a,b)+2*min(a,b); if(MODE==24)v=max(a,b)+3*min(a,b);
    if(MODE==25)v=(a+sqrt(ujk)-sqrt(Uj))/(a*b+1e-3); if(MODE==26)v=a+b+sqrt(ujk); if(MODE==27)v=a*a+b*b+ujk; if(MODE==28)v=(a+b)*(a+b)+ujk;
    if(MODE==29)v=a+sqrt(b*b+Ui); if(MODE==30)v=a+sqrt(ujk+b*b); if(MODE==18)v=b+sqrt(max(0.,1-Ui)); if(MODE==19)v=b*b/Ui+a*a; if(MODE==20)v=a+b+sqrt(Ui)*sqrt(Uj);
    if(xi>XM||xj>XM)continue;
    if(v>best.v){best.v=v;best.p=p;best.i=i;best.j=j;D q[8]={a,b,Ui,Uj,xi,xj,Q,s.W[i][j]};memcpy(best.q,q,sizeof q);}
  }}
R sim(const G&g,int st,bool pr=false){St s;for(int i=0;i<K;i++)for(int j=0;j<K;j++)s.d[i][j]=0,s.W[i][j]=1;R b;b.v=-1;b.p=b.i=b.j=0;const D*m=g.m.data();
  for(int p=0;p<P;p++){int i=g.a[p],j=g.b[p];D tot=g.u[p]/max(m[i],m[j]);D ds=DS*40./st;int n=(int)min(6000.*st/40.,ceil(max((D)st*.5,tot/ds)));D h=tot/n;if(h>ds)h=ds;
    int ev=max(1,n/12);
    for(int t=0;t<n;t++){if(s.W[i][j]<=0)break;D S=0;for(int k=0;k<K;k++)S+=m[k]*(s.d[i][k]*s.W[k][j]+s.d[j][k]*s.W[k][i]);if(S>=1)break;step(s,m,i,j,h);if(t%ev==ev-1||t==n-1||s.W[i][j]<.02)eval(s,m,p,b);}
    if(pr){printf(" after (%d,%d) u=%.3f: x=",i,j,g.u[p]);for(int a=0;a<K;a++){D x=0;for(int k=0;k<K;k++)x+=m[k]*s.d[a][k];printf("%.3f ",x);}printf(" W=");for(int a=0;a<K;a++){for(int c=0;c<=a;c++)printf("%.2f ",s.W[a][c]);printf("| ");}puts("");}}
  return b;}
G rnd(){G g;g.m.resize(K);D s=0;for(auto&x:g.m){x=exp(1.5*N());s+=x;}for(auto&x:g.m)x/=s;for(int p=0;p<P;p++){g.a.push_back(rng()%K);g.b.push_back(rng()%K);g.u.push_back(U()*.7);}return g;}
G mut(G g,D s,bool st){D t=0;for(auto&x:g.m){x*=exp(s*N());x=max(x,1e-3);t+=x;}for(auto&x:g.m)x/=t;for(auto&x:g.u)x=min(1.,max(0.,x+s*.4*N()));
  if(st&&U()<.3){int p=rng()%P;if(U()<.5)g.a[p]=rng()%K;else g.b[p]=rng()%K;}if(st&&U()<.1){int p=rng()%P,q=rng()%P;swap(g.a[p],g.a[q]);swap(g.b[p],g.b[q]);swap(g.u[p],g.u[q]);}return g;}
int main(int c,char**v){K=atoi(v[1]);P=atoi(v[2]);MODE=atoi(v[3]);rng.seed(atoi(v[4]));D tl=atof(v[5]);if(c>6)WMIN=atof(v[6]);if(c>7)XM=atof(v[7]);
  auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<D>(chrono::steady_clock::now()-t0).count();};vector<pair<D,G>>top;long ev=0;
  while(el()<tl){G g=rnd();D f=sim(g,40).v,s=.5;int fail=0;while(s>.004&&el()<tl){G h=mut(g,s,s>.05);D q=sim(h,40).v;ev++;if(q>=f){if(q>f+1e-7)fail=0;f=q;g=h;}else fail++;if(fail>150){s*=.6;fail=0;}}top.push_back({sim(g,160).v,g});}
  sort(top.begin(),top.end(),[](auto&a,auto&b){return a.first>b.first;});printf("MODE %d K %d P %d Wmin %.3f XM %.2f evals %ld runs %zu:",MODE,K,P,WMIN,XM,ev,top.size());for(int i=0;i<(int)min<size_t>(6,top.size());i++)printf(" %.5f",top[i].first);puts("");
  G&g=top[0].second;R r=sim(g,640,true);printf(" best %.5f at phase %d pair (%d,%d): Ti(j) %.3f Tj(i) %.3f Ui %.4f Uj %.4f xi %.3f xj %.3f Q %.3f Wij %.3f  m:",r.v,r.p,r.i,r.j,r.q[0],r.q[1],r.q[2],r.q[3],r.q[4],r.q[5],r.q[6],r.q[7]);for(D x:g.m)printf(" %.4f",x);puts("");}
