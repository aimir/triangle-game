// simulate finite plans (beta=2, untouched group 0) and test the lemmas and the certified inequalities S<=y0+Phi_a+Phi_b
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
using namespace std;const double lam=.4,c0=sqrt(lam/3);
double h(double x){return lam*x*(1-x);}
struct Z{double ta,tp,y0,a[7],b[7];};vector<Z> cert;
double Phi(const double*m,double x,double ta,double tp){double H=lam*(x*x/2-x*x*x/3),J=ta*x+(tp*tp-pow(max(tp-c0*x,0.),2))/c0;return x-2*m[0]*H+m[2]*(-2*x+x*x+2*H)+m[5]*(2*x-c0*x*x)+m[6]*J;}
int main(int c,char**v){double step=atof(v[1]);int plans=atoi(v[2]),seed=atoi(v[3]);FILE*f=fopen(v[4],"r");Z z;while(fscanf(f,"%lf%lf%lf",&z.ta,&z.tp,&z.y0)==3){for(int i=0;i<7;i++)if(!fscanf(f,"%lf",z.a+i))return 1;for(int i=0;i<7;i++)if(!fscanf(f,"%lf",z.b+i))return 1;cert.push_back(z);}
 mt19937_64 R(seed);auto U=[&]{return uniform_real_distribution<double>(0,1)(R);};
 double mS=9,mr=9,few=9,fewS=9,dens=9,pay=9,tot=9,coup=9,paG=9,id1=0,id2=0;vector<double> mc(cert.size(),9);double mthm=9;
 for(int P=0;P<plans;P++){int n=2+R()%7;vector<double> m(n);double s=0;for(int i=1;i<n;i++)s+=m[i]=pow(U(),1+2*(P%3))+.01;double z0=pow(10,-4*U())*.3;for(int i=1;i<n;i++)m[i]*=(1-z0)/s;m[0]=z0;
  double ta=.01+.15*U(),tp=.02+.25*U();double V=(log((1-ta)/ta)+log((1-tp)/tp))/(2*lam),ka=(1-exp(-2*V))/(2*V);
  vector<vector<double>>D(n,vector<double>(n,0)),H(n,vector<double>(n,1)),DT=D;vector<double>x(n,0),dint(n,0);struct Pl{double dt,t,A;int k;vector<double> Dk,DTk;};vector<vector<Pl>> hist(n);vector<vector<double>> r(n,vector<double>(n,0)),cc=r;
  auto ip=[&](const vector<double>&a,const vector<double>&b){double q=0;for(int i=0;i<n;i++)q+=m[i]*a[i]*b[i];return q;};
  int mode=R()%5,a=1+R()%(n-1),b=1+R()%(n-1),foc=1+R()%(n-1),foc2=1+R()%(n-1);double sw=pow(10,-3*U()),stop=U()*1.0+.02;long it=0;
  while(it<400000){it++;
   if(it==1||U()<sw*step*30||H[a][b]<=1e-9){int tr=0;do{if(mode==0){a=1+R()%(n-1);b=1+R()%(n-1);}else if(mode==1){a=foc;b=1+R()%(n-1);if(U()<.1)foc=1+R()%(n-1);}else if(mode==2){a=U()<.5?foc:foc2;b=1+R()%(n-1);}
      else{double bs=-9;for(int k=0;k<4;k++){int i=1+R()%(n-1),j=1+R()%(n-1);if(H[i][j]<=1e-9)continue;double q=mode==3?ip(D[i],H[j])+ip(D[j],H[i]):-(ip(D[i],H[j])+ip(D[j],H[i]))+(i==foc?.5:0);if(q>bs)bs=q,a=i,b=j;}}
      tr++;}while(H[a][b]<=1e-9&&tr<60);if(H[a][b]<=1e-9)break;}
   double A=ip(D[a],H[b]),C=ip(D[b],H[a]),S=A+C;if(1-S<mr)mr=1-S;
   double d=step/max(m[a],m[b]);double rate=2*max(0.,1-S);d=min(d,H[a][b]/max(rate,1e-9)+1e-12);
   // record
   auto rec=[&](int i,int k,double Aik){double dt=m[k]*d;hist[i].push_back({dt,x[i],Aik,k,D[k],DT[k]});dint[i]+=dt*(x[i]+dt/2-Aik);double lv=x[i]+dt/2;if(lv>=ta&&lv<=1-tp)DT[i][k]+=d;for(int j=0;j<n;j++)cc[i][j]+=2*dt*D[k][j]*H[i][j];r[i][k]+=rate*d;};
   vector<vector<double>> oDT=DT;rec(a,b,A);if(a!=b)rec(b,a,C);
   vector<double> Da=D[a],Db=D[b];D[a][b]+=d;if(a!=b)D[b][a]+=d;x[a]+=m[b]*d;if(a!=b)x[b]+=m[a]*d;
   for(int l=0;l<n;l++)for(int k=0;k<=l;k++){double e=0; // change of D^2
      auto D0=[&](int i,int j){return D[i][j]-(((i==a&&j==b)||(i==b&&j==a))?d:0);};if(l!=a&&l!=b&&k!=a&&k!=b)continue;for(int i=0;i<n;i++)e+=m[i]*(D[k][i]*D[l][i]-D0(k,i)*D0(l,i));H[k][l]*=exp(-2*e);H[l][k]=H[k][l];}
   H[a][b]=max(0.,H[a][b]-rate*d);H[b][a]=H[a][b];
   if(it%64==0){for(int i=1;i<n;i++)for(int j=1;j<=i;j++){double S=ip(D[i],H[j])+ip(D[j],H[i]);mthm=min(mthm,(1-S)-max(h(x[i]),h(x[j])));
      for(size_t q=0;q<cert.size();q++){Z&z=cert[q];mc[q]=min(mc[q],min(z.y0+Phi(z.a,x[i],z.ta,z.tp)+Phi(z.b,x[j],z.ta,z.tp),z.y0+Phi(z.a,x[j],z.ta,z.tp)+Phi(z.b,x[i],z.ta,z.tp))-S);}
      fewS=min(fewS,(2-x[i]-x[j])/c0-S);}
     if(*max_element(x.begin(),x.end())>stop&&U()<.02)break;}
  }
  // final tests
  for(int i=1;i<n;i++){if(hist[i].empty())continue;vector<double>uT(n,0),u(n,0);double tN=0,tt=0;for(auto&p:hist[i]){double xk=0;for(int j=0;j<n;j++){uT[j]+=2*p.dt*p.DTk[j];u[j]+=2*p.dt*p.Dk[j];xk+=m[j]*p.Dk[j];}tN+=p.dt*2*(ta+max(0.,tp-c0*p.A));tt+=p.dt*(2-2*c0*p.A);few=min(few,1-c0*p.A-xk);}
   double uN=0,ut=0,u2=0;for(int j=0;j<n;j++){uN+=m[j]*(u[j]-uT[j]);ut+=m[j]*u[j];u2+=m[j]*uT[j]*uT[j];}
   dens=min(dens,tN-uN);tot=min(tot,tt-ut);pay=min(pay,2*dint[i]-ka/2*u2);double nT=0;for(int j=0;j<n;j++)nT+=m[j]*DT[i][j]*DT[i][j];dens=min(dens,V-nT);
   double sr=0,sf=0,sc=0;for(int j=0;j<n;j++){sr+=m[j]*r[i][j];sf+=m[j]*H[i][j];sc+=m[j]*cc[i][j];}double e=(1-x[i])*(1-x[i])-2*dint[i]-sf;id1=min(id1,e);id2=max(id2,1-sr-sf-sc<0?-(1-sr-sf-sc):0);
   for(int b=1;b<n;b++){double L=0,Rr=0;for(auto&p:hist[i]){double g=H[b][p.k];if(g<=0)continue;Rr+=p.dt*g*log(1/g);for(int j=0;j<n;j++)L+=p.dt*g*m[j]*D[b][j]*2*p.Dk[j];}coup=min(coup,Rr-L);
     vector<double>G(n);double sG=0,cG=0;for(int j=0;j<n;j++){G[j]=1-H[b][j];sG+=m[j]*G[j];cG+=m[j]*G[j]*cc[i][j];}if(sG<1./32)paG=min(paG,28*sG*2*dint[i]-cG*cG);
     // few-open lemma general form
     double I=0,sH=0;for(int j=0;j<n;j++){I+=m[j]*D[b][j]*H[i][j];sH+=m[j]*H[i][j];}few=min(few,sH-lam*(1-2*x[b]/3)*I*I);}
  }}
 printf("step %g plans %d: min rho %.3f | theorem slack %.4f | few-open %.5f | S<=(X+Y)/c %.4f | density %.5f pay %.5f total %.5f coupling %.5f weighted pay %.6f | identity %.5f %.5f\ncert slacks:",step,plans,mr,mthm,few,fewS,dens,pay,tot,coup,paG,id1,id2);for(double q:mc)printf(" %.3f",q);puts("");}
