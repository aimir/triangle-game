// kernel flow with clone strategy. types 0,1 zero mass test vertices; search max of X=S01+sqrt(i01) , or S
#include <bits/stdc++.h>
using namespace std; int K; double bh; mt19937_64 rng; double U(){return uniform_real_distribution<double>(0,1)(rng);} double G(){return normal_distribution<double>(0,1)(rng);}
struct Op{int a,b;double t;}; struct P{vector<double> m;vector<Op> o;}; const int N=12;
struct St{double H[N][N],g[N][N];}; // g[i][j]= level of i from type j ; H open fraction
double T(const St&s,int i,int j){double r=0;for(int k=2;k<K;k++)r+=s.g[i][k]*s.H[j][k];return r;} // |N(i) cap U_j|
double inter(const P&p,const St&s){double r=0;for(int k=2;k<K;k++)r+=p.m[k]*s.H[0][k]*s.H[1][k];return r;}
int mode_; double minx;
double sim(const P&p,double h,St*out=0,double*Smax=0){St s;for(int i=0;i<K;i++)for(int j=0;j<K;j++)s.H[i][j]=1,s.g[i][j]=0;double best=-1;double sm=0;
 for(auto&o:p.o){int a=o.a,b=o.b;if(b<2)swap(a,b);if(b<2)continue;double left=o.t;int guard=0;
  while(left>1e-9&&guard++<100000){if(s.H[a][b]<1e-9)break;double S=T(s,a,b)+T(s,b,a);sm=max(sm,S);if(S>=1-1e-12){break;}
   double ma=a<2?0:p.m[a],mb=p.m[b];
   // raise a by d ; b by d*ma/mb. rho=d/mb
   double w=ma/mb;double d=min({left,h/max(1.,w)}); double rho=d/mb; double fr=2*bh*rho*(1-S);
   if(fr>s.H[a][b]&&fr>0){d*=s.H[a][b]/fr;rho=d/mb;left=0;}
   left-=d;
   static double dH[N][N];memset(dH,0,sizeof dH);
   // threats: b-k for k in N(a): dH_bk -=2bh*rho*ma*g_ak H_bk/m_k ; a-k for k in N(b): dH_ak -=2bh*rho*mb*g_bk*H_ak/m_k
   for(int k=2;k<K;k++){ double x=2*bh*rho*ma*s.g[a][k]*s.H[b][k]/p.m[k]; dH[b][k]+=x; if(b!=k)dH[k][b]+=x; else dH[b][k]+=x;
      double y=2*bh*rho*mb*s.g[b][k]*s.H[a][k]/p.m[k]; if(a>=2){dH[a][k]+=y; if(a!=k)dH[k][a]+=y; else dH[a][k]+=y;} else dH[a][k]+=y; }
   if(a==b){for(int i=0;i<K;i++)for(int j=0;j<K;j++)dH[i][j]*=0.5;}
   double f=2*bh*rho*(1-S); dH[a][b]+=f; if(a!=b&&a>=2)dH[b][a]+=f;
   for(int i=0;i<K;i++)for(int j=0;j<K;j++)s.H[i][j]=max(0.,s.H[i][j]-dH[i][j]);
   if(a==b)s.g[a][a]+=d; else {s.g[a][b]+=d;if(a>=2)s.g[b][a]+=d*w;}
   double x0=0,x1=0;for(int k=2;k<K;k++)x0+=s.g[0][k],x1+=s.g[1][k];
   double Sx=T(s,0,1)+T(s,1,0);double v=mode_==0?Sx+sqrt(inter(p,s)):Sx; if(min(x0,x1)<minx)v=0.5*min(x0,x1);
   if(v>best){best=v;if(out)*out=s;}
  }}
 if(Smax)*Smax=sm;return best;}
void norm(P&p){for(int r=0;r<6;r++){double s=0;for(int k=2;k<K;k++)s+=p.m[k];for(int k=2;k<K;k++)p.m[k]=max(1e-3,p.m[k]/s);}}
int main(int c,char**v){K=atoi(v[1])+2;bh=atof(v[2]);rng.seed(atoi(v[3]));double tl=atof(v[4]);int L=atoi(v[5]);mode_=atoi(v[6]);minx=atof(v[7]);
 clock_t t0=clock();auto el=[&]{return (clock()-t0)/(double)CLOCKS_PER_SEC;};P gb;double g=-1;int runs=0;vector<double> tops;
 while(el()<tl){runs++;P p;p.m.assign(K,0);for(int k=2;k<K;k++)p.m[k]=exp(1.5*G());norm(p);for(int i=0;i<L;i++)p.o.push_back({int(rng()%K),int(2+rng()%(K-2)),U()*.4});
  double f=sim(p,.03);double T=.03,sg=.3;for(int it=0;it<4000&&el()<tl;it++){T*=.9985;P q=p;int w=rng()%8;
    if(w==0){q.m[2+rng()%(K-2)]*=exp(sg*3*G());norm(q);} else if(w==1&&it<2500)q.o[rng()%L]={int(rng()%K),int(2+rng()%(K-2)),U()*.4}; else if(w==2&&it<2500){swap(q.o[rng()%L],q.o[rng()%L]);}
    else if(w==3){for(auto&o:q.o)o.t=max(0.,o.t*(1+sg*.3*G()));for(int k=2;k<K;k++)q.m[k]*=exp(sg*.3*G());norm(q);}
    else {int i=rng()%L;q.o[i].t=max(0.,q.o[i].t+sg*.3*G());}
    if(it%400==399)sg*=.6;
    double z=sim(q,.03);if(z>=f||U()<exp((z-f)/T)){p=q;f=z;}}
  tops.push_back(f);if(f>g){g=f;gb=p;}}
 St s;printf("K=%d bh=%.3f runs=%d",K-2,bh,runs);for(double h:{.03,.01,.003,.001,.0003})printf(" h%g:%.5f",h,sim(gb,h));double sm;sim(gb,.001,&s,&sm);printf(" danger %.3f\n m:",sm);for(int k=2;k<K;k++)printf(" %.4f",gb.m[k]);puts("");
 for(int i=0;i<K;i++){printf(" type %d g:",i);for(int k=2;k<K;k++)printf(" %.3f",s.g[i][k]);printf("  H:");for(int k=2;k<K;k++)printf(" %.3f",s.H[i][k]);puts("");}
 for(auto&o:gb.o)if(o.t>1e-3)printf(" (%d,%d,%.3f)",o.a,o.b,o.t);puts("");}
