// Independent rigorous check of Theorem 1 of robust.tex (cases ii, iii, iv) by branch and bound with outward rounding.
// Reduction (derived from H1-H6, not from the proof in the text). Units: divide by y; s=w/y, Delta = theta w^2 + e2-part.
//   R=<r,phi> >= Y-(w^2-Delta)-e2-sqrt(28 Y (Delta+e4))-e4',  Y>=Y0=2y-y^2-e5, increasing in Y as Y0>=7(Delta+e4) (checked in every box)
//   P=<p,phi> >= max(0,(R-e3)/(2(1+k))),   1-S = w+P-I,  I<=y, and for y>=w
//   I^2 (1-k)(1-2y/3)/2 <= (5/4-theta) w^2   [iii]      or  <= (5/4) w^2   [iv]
// usage: corner_bnb [gain] [e5/y]
// We show (1-S - max(h(x),h(y)))/y - g*max(s,1) >= 0, g=1/60.  In (iii),(iv) h(y)>=h(x); in (ii) both are bounded by w(1-w)/2 (w<=.01).
#include <cstdio>
#include <cmath>
#include <vector>
#include <algorithm>
#include <cstdlib>
using namespace std;
static double dn(double x){return nextafter(x,-INFINITY);} static double up(double x){return nextafter(x,INFINITY);}
struct T{double a,b;}; // interval
T operator+(T x,T y){return{dn(x.a+y.a),up(x.b+y.b)};} T operator-(T x,T y){return{dn(x.a-y.b),up(x.b-y.a)};}
T operator*(T x,T y){double p[4]={x.a*y.a,x.a*y.b,x.b*y.a,x.b*y.b};return{dn(*min_element(p,p+4)),up(*max_element(p,p+4))};}
T inv(T x){return{dn(1/x.b),up(1/x.a)};} T sq(T x){return{dn(sqrt(max(0.,x.a))),up(sqrt(max(0.,x.b)))};}
T C(double c){return{dn(c),up(c)};}
T mx0(T x){return{max(0.,x.a),max(0.,x.b)};} T mn(T x,T y){return{min(x.a,y.a),min(x.b,y.b)};} T mx(T x,T y){return{max(x.a,y.a),max(x.b,y.b)};}
double g, e5=1e-3; int mode; // mode 2,3,4
T val(T y,T s,T th,bool&mono){
  T one=C(1),k=C(1e-3);
  T Dy=th*s*s*y+C(1e-6), D4=Dy+C(1e-6);            // Delta/y , (Delta+e4)/y with Delta<=theta w^2+e2
  T Y=C(2)-y-C(e5);                               // Y0/y
  mono = Y.a>=(C(7)*D4).b;
  T R=Y-(one-th)*s*s*y-C(1e-6)-sq(C(28)*Y*D4)-C(1e-3); // the +e2-part of Delta in -(w^2-Delta) is dropped (>=0)
  T P=mx0((R-C(1e-3))*inv(C(2)*(one+k)));
  T I=one;
  if(mode!=2){T lam=C(2)*inv((one-k)*(one-C(2)*y*inv(C(3)))); T a=mode==3?C(1.25)-th:C(1.25); I=mn(one,sq(lam*a)*s);}
  T h= mode==2? s*(one-s*y)*C(.5) : (one-y)*C(.5);
  return s+P-I-h-C(g)*mx(s,one);
}
long cnt=0,bad=0;
void rec(T y,T s,T th,int d){
  cnt++; bool mono; 
  // restrict to the domain
  if(mode==2 && s.a*y.a>.01) return; if(mode==4 && s.a*y.a>5e-6) return;
  if(mode==4 && y.a>.01 && s.a>.1) return; 
  T v=val(y,s,th,mono);
  if(v.a>=0&&mono) return;
  if(d>60||cnt>400000000){bad++; if(bad<4)printf("  open box y[%g,%g] s[%g,%g] th[%g,%g] v[%g,%g] mono %d\n",y.a,y.b,s.a,s.b,th.a,th.b,v.a,v.b,mono); return;}
  double wy=(y.b-y.a)/(mode==2?.01:.3), ws=(s.b-s.a)*2, wt=(th.b-th.a)*(s.b*s.b*y.b>1e-4?1:.1);
  if(wy>=ws&&wy>=wt){double m=(y.a+y.b)/2;rec({y.a,m},s,th,d+1);rec({m,y.b},s,th,d+1);}
  else if(ws>=wt){double m=(s.a+s.b)/2;rec(y,{s.a,m},th,d+1);rec(y,{m,s.b},th,d+1);}
  else {double m=(th.a+th.b)/2;rec(y,s,{th.a,m},d+1);rec(y,s,{m,th.b},d+1);}
}
void run(const char*n,int m,double y1,double s0,double s1){mode=m;cnt=bad=0;rec({0,up(y1)},{s0,up(s1)},{0,1},0);printf("%s: boxes %ld, not proved %ld -> %s\n",n,cnt,bad,bad?"FAIL":"PROVED");}
int main(int c,char**v){ g=c>1?atof(v[1]):1./60; g=up(g); if(c>2)e5=atof(v[2]); printf("gain constant %g, e5 = %g y\n",g,e5);
  run("(ii)  w/4<=y<=w<=1/100            ",2,.01,1,4);
  run("(iii) w<=y<=1/100                 ",3,.01,0,1);
  run("(iii) w<=y/10, y<=9/10            ",3,.9,0,.1);
  run("(iv)  w<=y<=1/100, w<=5e-6        ",4,.01,0,1);
  run("(iv)  w<=y/10, y<=9/10, w<=5e-6   ",4,.9,0,.1);
}
