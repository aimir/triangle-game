// Non-rigorous global optimisation of M of (A:M), written from the text of the paper.
// raw8: literal formula in the 8 variables (U,V,f,t) for both rows.  red4: t and U eliminated in closed form.
#include <cstdio>
#include <cmath>
#include <random>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdlib>
using namespace std;
typedef double D; typedef mt19937_64 RNG;
struct R{D K,om,al,a1,ga,l,z;};
static D L(D g){return g<=0?0:-g*log(g);}
static D N(const R&r,D g){return 1-g-r.ga*L(g);}
// literal M: x = (U,W,X,t) per row, V=W*U, f=X*e^{-U}
static D raw(const R&a,const R&b,int ta,int tb,const D*x){
  D Ua=x[0],Va=x[1]*Ua,ea=exp(-Ua),f=x[2]*ea,t=x[3];
  D Ub=x[4],Vb=x[5]*Ub,eb=exp(-Ub),g=x[6]*eb,s=x[7];
  auto T=[](const R&r,int ty,D t,D g){return ty==0?0.5*(r.K-r.al)*t-N(r,g)/(2*(1-t)):(r.K-r.al)-(4-5*r.a1)*(1-g)+4*r.ga*L(g);};
  D taua=ta==0?1/(2*(1-t)):4,taub=tb==0?1/(2*(1-s)):4;
  D A=a.al*(1-f)+(ea-f)*T(a,ta,t,g)-a.om*max(0.0,a.z*Ua-7*a.z*a.z)-a.l*Ua-a.a1*(exp(-Va)-ea)-a.ga*Va*(eb-g)*taub;
  D B=b.al*(1-g)+(eb-g)*T(b,tb,s,f)-b.om*max(0.0,b.z*Ub-7*b.z*b.z)-b.l*Ub-b.a1*(exp(-Vb)-eb)-b.ga*Vb*(ea-f)*taua;
  return A+B;
}
// reduced: x=(X_a,s_a,X_b,s_b), s=e^{-V}, f=X s ; type maxima taken inside
static D psi(const R&r,int ty,D g,D gVo){ // max over t of T-gVo*tau
  D k=r.K-r.al;
  if(ty==0){D Q=N(r,g)+gVo; if(Q<0)Q=0; return Q<=k?0.5*k-sqrt(k*Q):-Q/2;}
  return k-(4-5*r.a1)*(1-g)+4*r.ga*L(g)-4*gVo;
}
static D part(const R&r,D f,D s,D P,D*aopt=0){
  D wz=r.om*r.z,ak=exp(-7*r.z),c=-(r.a1+P),a0;
  if(c<=0)a0=1e9; else if(r.l/ak<=c&&c<=(r.l+wz)/ak)a0=ak; else if(c<r.l/ak)a0=r.l/c; else a0=(r.l+wz)/c;
  D a=min(max(a0,f),s); if(aopt)*aopt=a;
  D la=a>0?log(a):-1e4;
  return r.al*(1-f)-r.a1*s+r.a1*a+(a-f)*P+r.l*la+wz*min(0.0,la+7*r.z);
}
static D red(const R&a,const R&b,int ta,int tb,const D*x,D*o=0){
  D f=x[0]*x[1],g=x[2]*x[3];
  D Va=x[1]>0?-log(x[1]):1e4,Vb=x[3]>0?-log(x[3]):1e4;
  D Pa=psi(a,ta,g,b.ga*Vb),Pb=psi(b,tb,f,a.ga*Va);
  return part(a,f,x[1],Pa,o)+part(b,g,x[3],Pb,o?o+1:0);
}
template<class F> static D ascend(F fn,vector<D>&x,const vector<D>&hi,RNG&rng){
  int n=x.size(); D v=fn(x.data()); D st=0.2; normal_distribution<D> G; vector<D>y(n);
  int fail=0;
  while(st>1e-9){
    int sparse=rng()%3;
    for(int i=0;i<n;i++){D d=G(rng)*st*hi[i]; if(sparse&&(int)(rng()%n)>1)d=0; y[i]=min(hi[i],max(0.0,x[i]+d));}
    D w=fn(y.data());
    if(w>v){v=w;x=y;fail=0;st*=1.3;if(st>0.5)st=0.5;}
    else if(++fail>12*n){st*=0.6;fail=0;}
  }
  return v;
}
int main(int argc,char**argv){
  int starts=argc>1?atoi(argv[1]):200; int l0=argc>2?atoi(argv[2]):1,l1=argc>3?atoi(argv[3]):19;
  FILE*fp=fopen("../table.txt","r"); vector<array<D,15>>T; array<D,15>v; 
  while(true){bool ok=true;for(int i=0;i<15;i++)if(fscanf(fp,"%lf",&v[i])!=1){ok=false;break;} if(!ok)break;T.push_back(v);}
  RNG rng(12345); uniform_real_distribution<D>U01(0,1);
  for(int li=l0;li<=l1;li++){
    auto&w=T[li-1]; R a{w[1],w[2],w[3],w[4],w[5],w[6],w[7]},b{w[8],w[9],w[10],w[11],w[12],w[13],w[14]};
    for(int ty=0;ty<4;ty++){
      int ta=ty&1,tb=ty>>1; D best=-1e9,bestr=-1e9; vector<D>bx,br;
      for(int s=0;s<starts;s++){
        vector<D>x(4);for(auto&q:x){q=U01(rng);int m=rng()%6;if(m==0)q=1-pow(10,-5*q);if(m==1)q=pow(10,-5*q);if(m==2)q=rng()%2;}
        D m=ascend([&](const D*y){return red(a,b,ta,tb,y);},x,vector<D>(4,1.0),rng);
        if(m>best){best=m;bx=x;}
      }
      // grid for red4 incl. all edges, squared spacing near the ends
      const int n=33; D gm=-1e9; D gr[n];for(int i=0;i<n;i++){D q=i/(D)(n-1);gr[i]=q*q*(3-2*q);}
      for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++)for(int m=0;m<n;m++){D x[4]={gr[i],gr[j],gr[k],gr[m]};D q=red(a,b,ta,tb,x);if(q>gm)gm=q;}
      vector<D>hi={6,1,1,1-1e-12,6,1,1,1-1e-12};
      for(int s=0;s<starts;s++){
        vector<D>x(8);for(int i=0;i<8;i++){D q=U01(rng);int m=rng()%6;if(m==0)q=1-pow(10,-6*q);if(m==1)q=pow(10,-6*q);if(m==2)q=rng()%2;x[i]=min(hi[i],q*hi[i]);}
        D m=ascend([&](const D*y){return raw(a,b,ta,tb,y);},x,hi,rng);
        if(m>bestr){bestr=m;br=x;}
      }
      D o[2];red(a,b,ta,tb,bx.data(),o); D mm=max(best,max(gm,bestr));
      printf("line %2d type %c%c  max(M)-y0: reduced %.3e raw %.3e grid %.3e | at f=%.4f g=%.4f Ua=%.4f Va=%.4f Ub=%.4f Vb=%.4f %s\n",li,"AB"[ta],"AB"[tb],best-w[0],bestr-w[0],gm-w[0],
        bx[0]*bx[1],bx[2]*bx[3],-log(o[0]),-log(bx[1]),-log(o[1]),-log(bx[3]),mm>w[0]?"<<<<< VIOLATION":"");
      fflush(stdout);
    }
  }
}
