// Rigorous check of Proposition (b): covering of {0<=y<=x<=1} with margin MARG.
// All real numbers are enclosed with explicit outward rounding (fesetround is avoided; every operation is widened by one ulp each side).
#include <cstdio>
#include <cmath>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdlib>
using namespace std; typedef double D;
static D up(D x){return nextafter(x,INFINITY);} static D dn(D x){return nextafter(x,-INFINITY);}
struct I{D l,h; I(D a=0):l(a),h(a){} I(D a,D b):l(a),h(b){}};
static I operator+(I a,I b){return I(dn(a.l+b.l),up(a.h+b.h));}
static I operator-(I a,I b){return I(dn(a.l-b.h),up(a.h-b.l));}
static I operator*(I a,I b){D p[4]={a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h};return I(dn(*min_element(p,p+4)),up(*max_element(p,p+4)));}
static I dec(D x){return I(dn(x),up(x));} // decimal constant read from the table
static const I S6(2.449489742783177,2.449489742783179), S6i(0.4082482904638629,0.4082482904638632), THIRD(0.3333333333333333,0.33333333333333337);
struct R{I K,om,al,a1,ga,l,z;};
static I Phi(const R&r,D x){I X(x),X2=X*X;return X-r.al*(I(2)*X-X2)+r.l*(I(2)*X-X2*S6i)-(r.K-r.al)*(X2*I(0.5)-X2*X*THIRD);}
static D hmax(D l,D h){ if(l<=0.5&&h>=0.5)return 0.125; D x=h<0.5?h:l; I q=I(0.5)*I(x)*(I(1)-I(x)); return q.h;}
static vector<array<I,15>>T; static vector<R>ra,rb;
static D MARG=1e-5; static int MAXD=16; static long nsq=0,bad=0; static D worst=-1e9; static vector<long>use(23);
// upper bound for S+max h on [x0,x1]x[y0,y1]; returns min over the bounds
static D best(D x0,D x1,D y0,D y1,int&wh){
  D H=max(hmax(x0,x1),hmax(y0,y1)); D b=1e9; wh=-1;
  D s=up(up(x1+y1)+H); if(s<b){b=s;wh=0;}
  I q=S6*(I(2)-I(x0)-I(y0)); s=up(q.h+H); if(s<b){b=s;wh=1;}
  for(size_t i=0;i<ra.size();i++){D pa=max(Phi(ra[i],x0).h,Phi(ra[i],x1).h),pb=max(Phi(rb[i],y0).h,Phi(rb[i],y1).h);
    s=up(up(up(T[i][0].h+pa)+pb)+H); if(s<b){b=s;wh=3+i;}}
  return b;
}
static bool lemcor(D x0,D x1,D y0,D y1){ // whole square inside assumption of Lemma cor: w,y<=1/100 or (y<=9/10 and w<=y/10)
  D w=up(1-x0); if(w<=dn(0.01)&&y1<=dn(0.01))return true; return y1<=dn(0.9)&&up(10*w)<=y0;
}
static void rec(D x0,D x1,D y0,D y1,int d){
  if(y0>x1)return; // only y<=x
  if(lemcor(x0,x1,y0,y1)){nsq++;use[2]++;return;}
  int wh; D b=best(x0,x1,y0,y1,wh);
  if(b<=dn(1-MARG)){nsq++;use[wh]++; return;}
  if(d>=MAXD){bad++; if(bad<5)printf("NOT COVERED near x=%.9f y=%.9f bound-1=%g\n",x0,y0,b-1); return;}
  D xm=(x0+x1)/2,ym=(y0+y1)/2; // dyadic, exact
  rec(x0,xm,y0,ym,d+1);rec(xm,x1,y0,ym,d+1);rec(x0,xm,ym,y1,d+1);rec(xm,x1,ym,y1,d+1);
}
int main(int argc,char**argv){
  if(argc>1)MARG=atof(argv[1]); if(argc>3)MAXD=atoi(argv[3]);
  FILE*fp=fopen("../table.txt","r"); D v;
  while(true){array<I,15>w;bool ok=true;for(int i=0;i<15;i++){if(fscanf(fp,"%lf",&v)!=1){ok=false;break;}w[i]=dec(v); if(v==0)w[i]=I(0);} if(!ok)break;T.push_back(w);
    ra.push_back({w[1],w[2],w[3],w[4],w[5],w[6],w[7]});rb.push_back({w[8],w[9],w[10],w[11],w[12],w[13],w[14]});}
  rec(0,1,0,1,0);
  printf("lines %zu margin %g: squares %ld, not covered %ld\n",T.size(),MARG,nsq,bad);
  printf("used: x+y %ld, sqrt6 %ld, Lemma cor %ld, lines:",use[0],use[1],use[2]);for(int i=3;i<22;i++)printf(" %ld",use[i]);puts("");
  // non-rigorous: smallest margin on a fine grid outside Lemma cor, ignoring the squares
  if(argc>3)MAXD=atoi(argv[3]); if(argc>2&&atoi(argv[2])>0){int n=atoi(argv[2]);D m=1e9,mx=0,my=0;int mw=0;vector<D>lm(23,1e9);
    for(int i=0;i<=n;i++)for(int j=0;j<=i;j++){D x=(D)i/n,y=(D)j/n;if(lemcor(x,x,y,y))continue;int wh;D b=1-best(x,x,y,y,wh);if(b<m){m=b;mx=x;my=y;mw=wh;}lm[wh]=min(lm[wh],b);}
    printf("grid %d: smallest margin %.4e at x=%.5f y=%.5f (bound %d)\n",n,m,mx,my,mw-2);}
}
