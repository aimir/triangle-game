// Fluid model of the "mirror" strategy P*: Maker edge between types (a,b) -> Breaker closes real threats, puts all free
// edges uniformly on unclaimed pairs of types (a,b).  Types 0,1 = test particles (mass 0), 2..K-1 mass types.
// Adversarial random search over Maker schedules, maximising S(0,1)=T01+T10 (danger if >1) while pair (0,1) open,
// or immediate danger T_a(b)+T_b(a) on a played pair.
#include <bits/stdc++.h>
using namespace std; int K; double beta_; 
struct Op{int a,b;double amt;}; struct P{vector<double> m;vector<Op> ops;};
mt19937_64 rng; double U(){return uniform_real_distribution<double>(0,1)(rng);} 
struct Res{double best;double budget;double x0,x1;};
Res eval(const P&p,double h,bool pr=false){ static double k[12][12],n[12][12]; for(int i=0;i<K;i++)for(int j=0;j<K;j++)k[i][j]=n[i][j]=0;
 auto T=[&](int i,int j){double s=0;for(int l=2;l<K;l++)s+=n[j][l]*(1-k[i][l]);return s;}; // threats at i when playing (i,j): N(j) cap U_i
 double best=0,bud=0; auto claim=[&](int i,int l,double amt_per_i){ // amount of claims per vertex i on type l; 
    if(l<2)return; if(i<2){k[i][l]=min(1.,k[i][l]+amt_per_i/p.m[l]);}
    else{ if(i==l){k[i][i]=min(1.,k[i][i]+2*amt_per_i/p.m[i]);} else {double v=min(1.,k[i][l]+amt_per_i/p.m[l]);k[i][l]=k[l][i]=v;}} };
 Res r{0,0,0,0};
 for(auto&o:p.ops){int a=o.a,b=o.b; double left=o.amt; if(b<2)continue; 
  while(left>1e-12){ if(k[a][b]>=1-1e-9)break; double wr=a<2?0:p.m[a]/p.m[b]; double d=min(h/max(1.,wr),left);left-=d; // raise of a and of b both <= h
    double Ta=T(a,b),Tb=T(b,a); double S=Ta+Tb; if(S>best){best=S;r.x0=-a;r.x1=-b;} double phi=max(0.,1-S);
    // threats: at a: N(b)cap U_a ; at b: N(a) cap U_b
    double ca[12],cb[12];for(int l=2;l<K;l++){ca[l]=n[b][l]*(1-k[a][l]);cb[l]=n[a][l]*(1-k[b][l]);}
    double ma=a<2?0:p.m[a],mb=p.m[b]; double w=ma/mb; // raise of b per raise of a
    if(a==b){ n[a][a]+=d; for(int l=2;l<K;l++)claim(a,l,beta_*d*(ca[l])/ (l==a?1:1)*0.5*(l==a?1:2)); claim(a,a,beta_*phi*d*0.5); bud+=ma*d; }
    else { n[a][b]+=d; if(a>=2){n[b][a]+=d*w;bud+=2*ma*d;}
      for(int l=2;l<K;l++){claim(a,l,beta_*ca[l]*d*(l==a?0.5*2:1)); if(a>=2)claim(b,l,beta_*cb[l]*d*w);} claim(a,b,beta_*phi*d);} 
    if(true){double S01=T(0,1)+T(1,0); if(S01>best){best=S01;double x0=0,x1=0;for(int l=2;l<K;l++){x0+=n[0][l];x1+=n[1][l];}r.x0=x0;r.x1=x1;}}
  }}
 r.best=best;r.budget=bud; if(pr){printf(" k0:");for(int l=2;l<K;l++)printf(" %.2f",k[0][l]);printf(" k1:");for(int l=2;l<K;l++)printf(" %.2f",k[1][l]);printf(" n0:");for(int l=2;l<K;l++)printf(" %.2f",n[0][l]);printf(" n1:");for(int l=2;l<K;l++)printf(" %.2f",n[1][l]);printf(" levels:");for(int i=2;i<K;i++){double s=0;for(int l=2;l<K;l++)s+=n[i][l];printf(" %.2f",s);}puts("");}
 return r;}
int main(int c,char**v){K=atoi(v[1])+2;beta_=atof(v[2]);rng.seed(atoi(v[3]));double tl=atof(v[4]);int nop=atoi(v[5]);
 auto rnd=[&](){P p;p.m.assign(K,0);double s=0;for(int i=2;i<K;i++)s+=p.m[i]=.05-log(U()+1e-9);for(int i=2;i<K;i++)p.m[i]/=s;for(int i=0;i<nop;i++){int a=rng()%K,b=2+rng()%(K-2);p.ops.push_back({a,b,U()*.5});}return p;};
 clock_t t0=clock();P gb;double g=0; while((clock()-t0)/(double)CLOCKS_PER_SEC<tl){P cur=rnd();double f=eval(cur,.02).best;double T=.03;for(int it=0;it<1500 && (clock()-t0)/(double)CLOCKS_PER_SEC<tl;it++){T*=.996;P q=cur;int w=rng()%5;
   if(w==0){int i=2+rng()%(K-2);q.m[i]=max(.02,q.m[i]*exp(U()-.5));for(int rep=0;rep<8;rep++){double s=0;for(int j=2;j<K;j++)s+=q.m[j];for(int j=2;j<K;j++)q.m[j]=max(.02,q.m[j]/s);}}
   else if(w==1){int i=rng()%nop;q.ops[i]={int(rng()%K),int(2+rng()%(K-2)),U()*.6};} else if(w==2){int i=rng()%nop,j=rng()%nop;swap(q.ops[i],q.ops[j]);}
   else {int i=rng()%nop;q.ops[i].amt=max(0.,q.ops[i].amt+(U()-.5)*.1);}
   double z=eval(q,.02).best; if(z>=f||U()<exp((z-f)/T)){cur=q;f=z;} if(f>g){g=f;gb=cur;}}}
 for(double h:{.01,.002,.0005}){auto r=eval(gb,h);printf("K=%d beta=%.2f seed=%s h=%g  max S=%.4f budget=%.3f x0=%.3f x1=%.3f\n",K-2,beta_,v[3],h,r.best,r.budget,r.x0,r.x1);} eval(gb,.002,true);
 printf(" masses:");for(int i=2;i<K;i++)printf(" %.3f",gb.m[i]);puts("");for(auto&o:gb.ops)printf(" (%d,%d,%.2f)",o.a,o.b,o.amt);puts("");}
