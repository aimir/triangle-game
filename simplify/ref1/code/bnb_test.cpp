
#define main bnb_main
#include "bnb.cpp"
#undef main
#include <random>
static double rawM(const double*w,int ta,int tb,double Ua,double Va,double f,double t,double Ub,double Vb,double g,double u){
  auto L=[](double g){return g<=0?0:-g*log(g);};
  auto one=[&](const double*r,const double*o,int ty,double U,double V,double f,double t,double g,double eb,double taub){
    double K=r[0],om=r[1],al=r[2],a1=r[3],ga=r[4],l=r[5],z=r[6],N=1-g-ga*L(g),e=exp(-U);
    double T=ty==0?.5*(K-al)*t-N/(2*(1-t)):(K-al)-(4-5*a1)*(1-g)+4*ga*L(g);
    return al*(1-f)+(e-f)*T-om*max(0.0,z*U-7*z*z)-l*U-a1*(exp(-V)-e)-ga*V*(eb-g)*taub;};
  double ea=exp(-Ua),eb=exp(-Ub),taua=ta?4:1/(2*(1-t)),taub=tb?4:1/(2*(1-u));
  return one(w+1,w+8,ta,Ua,Va,f,t,g,eb,taub)+one(w+8,w+1,tb,Ub,Vb,g,u,f,ea,taua);}
int main(){
  FILE*fp=fopen("../table.txt","r"); vector<array<double,15>>T; double v;
  while(true){array<double,15>w;bool ok=true;for(int i=0;i<15;i++)if(fscanf(fp,"%lf",&w[i])!=1){ok=false;break;} if(!ok)break;T.push_back(w);}
  mt19937_64 rng(7); uniform_real_distribution<double>U(0,1); long tests=0,viol=0,vn=0; double tight=1e9;
  for(int it=0;it<300000;it++){
    int li=rng()%19; ta=rng()&1;tb=rng()&1; array<I,15>w;for(int i=0;i<15;i++)w[i]=dec(T[li][i]); ra=mk(w,1);rb=mk(w,8);
    Box b;double sz=pow(10,-3*U(rng));for(int i=0;i<4;i++){double c=U(rng);int m=rng()%5;if(m==0)c=0;if(m==1)c=1;b.l[i]=max(0.0,c-sz*U(rng));b.h[i]=min(1.0,c+sz*U(rng));}
    D nat=valueUp(b.l,b.h),mb=INF;int sd;bool ok=meanBound(b,mb,sd);
    for(int k=0;k<60;k++){double x[4];for(int i=0;i<4;i++){double q=U(rng);int m=rng()%4;if(m==0)q=0;if(m==1)q=1;x[i]=b.l[i]+q*(b.h[i]-b.l[i]);}
      if(x[1]<1e-12||x[3]<1e-12)continue;
      double f=x[0]*x[1],g=x[2]*x[3]; double ea=max(f,1e-300)+U(rng)*(x[1]-f),eb=max(g,1e-300)+U(rng)*(x[3]-g);
      // also use the optimal a (from a0pt) half of the time
      double t=1-pow(U(rng),2),u=1-pow(U(rng),2); if(t>=1)t=0;if(u>=1)u=0;
      if(k%2){double ga=T[li][5],kk=T[li][1]-T[li][3];auto N=[&](int o,double g){return 1-g+T[li][o+4]*(g>0?g*log(g):0);};
        double Qa=N(1,g)-T[li][12]*log(x[3]),Qb=N(8,f)-ga*log(x[1]),kb=T[li][8]-T[li][10]; t=Qa<kk?1-sqrt(max(Qa,1e-14)/kk):0;u=Qb<kb?1-sqrt(max(Qb,1e-14)/kb):0;
        P3 A=Psi(ra,ta,I(g),rb.ga*(-ln(I(x[3]))),false),B=Psi(rb,tb,I(f),ra.ga*(-ln(I(x[1]))),false);
        ea=clampd(a0pt(ra,ra.a1.l+A.v.h).l,max(f,1e-300),x[1]);eb=clampd(a0pt(rb,rb.a1.l+B.v.h).l,max(g,1e-300),x[3]);}
      double m=rawM(T[li].data(),ta,tb,-log(ea),-log(x[1]),f,t,-log(eb),-log(x[3]),g,u);
      tests++; if(m>nat+1e-9){vn++; if(vn<4)printf("natural bound violated by %g\n",m-nat);} if(ok&&m>mb+1e-9){viol++; if(viol<4)printf("mean bound violated by %g\n",m-mb);} if(ok)tight=min(tight,mb-m);
    }}
  printf("tests %ld, violations natural %ld, mean value %ld, smallest slack of mean value bound %.2e\n",tests,vn,viol,tight);
}
