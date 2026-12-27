// Fluid mirror strategy; adversarial search for violations of a candidate invariant on the test pair (0,1).
// mode 0: S+sqrt(c)   mode 1: S   (S=threats if 01 played, c=measure of w open to both)
#include <bits/stdc++.h>
using namespace std; int K,mode_; double B; mt19937_64 rng; double U(){return uniform_real_distribution<double>(0,1)(rng);}
struct Op{int a,b;double amt;}; struct P{vector<double> m;vector<Op> ops;}; const int N=8; struct St{double p[N][N],n[N][N];};
double T(const St&s,int i,int j){double r=0;for(int l=2;l<K;l++)r+=s.n[j][l]*s.p[i][l];return r;}
// derivative for playing (a,b), unit raise of a
void der(const P&P_,const St&s,int a,int b,St&d){memset(&d,0,sizeof d);const auto&m=P_.m;double Ta=T(s,a,b),Tb=T(s,b,a),phi=max(0.,1-Ta-Tb);
 auto cl=[&](int i,int l,double perI){ if(i<2){d.p[i][l]-=perI/m[l];} else if(i==l)d.p[i][i]-=2*perI/m[i]; else {d.p[i][l]-=perI/m[l];d.p[l][i]-=perI/m[l];} };
 if(a==b){d.n[a][a]+=1;for(int l=2;l<K;l++)cl(a,l,B*s.n[a][l]*s.p[a][l]);cl(a,a,B*phi/2);return;}
 double w=a<2?0:m[a]/m[b];d.n[a][b]+=1;if(a>=2)d.n[b][a]+=w;
 for(int l=2;l<K;l++){cl(a,l,B*s.n[b][l]*s.p[a][l]);if(a>=2)cl(b,l,B*w*s.n[a][l]*s.p[b][l]);}cl(a,b,B*phi);}
void add(St&s,const St&d,double h){for(int i=0;i<K;i++)for(int l=0;l<K;l++){s.n[i][l]+=h*d.n[i][l];s.p[i][l]=max(0.,s.p[i][l]+h*d.p[i][l]);}}
double val(const P&q,const St&s){double S=T(s,0,1)+T(s,1,0),c=0;for(int l=2;l<K;l++)c+=q.m[l]*s.p[0][l]*s.p[1][l];return mode_?S:(S+sqrt(c));}
double danger,minx=0; double eval(const P&q,double h,St*out=0){St s;for(int i=0;i<N;i++)for(int j=0;j<N;j++){s.p[i][j]=1;s.n[i][j]=0;}double best=0;danger=0;St d,mid,bs=s;
 for(auto&o:q.ops){if(o.b<2)continue;double left=o.amt;while(left>1e-9){if(s.p[o.a][o.b]<1e-6)break;double wr=o.a<2?0:q.m[o.a]/q.m[o.b],e=min({h/max(1.,wr),left,.2*s.p[o.a][o.b]*min(q.m[o.b],o.a<2?1.:q.m[o.a])/B+1e-4});left-=e;
   {double D=T(s,o.a,o.b)+T(s,o.b,o.a);danger=max(danger,D);if(D>=1){if(out)*out=bs;return max(best,mode_==1?1.:best);}} der(q,s,o.a,o.b,d);mid=s;add(mid,d,e/2);der(q,mid,o.a,o.b,d);add(s,d,e);double xa=0,xb=0;for(int l=2;l<K;l++)xa+=s.n[0][l],xb+=s.n[1][l];double v=(xa+xb<.2||min(xa,xb)<minx)?0.1*min(minx,min(xa,xb)):val(q,s);if(v>best){best=v;bs=s;}}} if(out)*out=bs;return best;}
int main(int c,char**v){K=atoi(v[1])+2;B=atof(v[2]);rng.seed(atoi(v[3]));double tl=atof(v[4]);int nop=atoi(v[5]);mode_=atoi(v[6]);minx=atof(v[7]);
 auto norm=[&](P&p){for(int r=0;r<8;r++){double s=0;for(int j=2;j<K;j++)s+=p.m[j];for(int j=2;j<K;j++)p.m[j]=max(.02,p.m[j]/s);}};
 clock_t t0=clock();auto el=[&]{return (clock()-t0)/(double)CLOCKS_PER_SEC;};P gb;double g=-1;int runs=0;
 while(el()<tl){runs++;P cur;cur.m.assign(K,0);for(int i=2;i<K;i++)cur.m[i]=-log(U()+1e-9);norm(cur);for(int i=0;i<nop;i++)cur.ops.push_back({int(rng()%K),int(2+rng()%(K-2)),U()*.4});
  double f=eval(cur,.02),Te=.02;for(int it=0;it<6000&&el()<tl;it++){Te*=.999;P q=cur;int w=rng()%6;
   if(w==0){int i=2+rng()%(K-2);q.m[i]*=exp(1.5*(U()-.5));norm(q);} else if(w==1){q.ops[rng()%nop]={int(rng()%K),int(2+rng()%(K-2)),U()*.5};}
   else if(w==2)swap(q.ops[rng()%nop],q.ops[rng()%nop]); else {int i=rng()%nop;q.ops[i].amt=max(0.,q.ops[i].amt+(U()-.5)*(w==3?.2:.03));}
   double z=eval(q,.02);if(z>=f||U()<exp((z-f)/Te)){cur=q;f=z;}if(f>g){g=f;gb=cur;}}}
 St s;printf("K=%d beta=%.3f mode=%d seed=%s runs=%d:",K-2,B,mode_,v[3],runs);for(double h:{.02,.005,.001,.0003})printf("  h=%g %.5f",h,eval(gb,h));printf("  danger %.4f\n",danger);
 eval(gb,.001,&s);double x0=0,x1=0,cc=0;for(int l=2;l<K;l++){x0+=s.n[0][l];x1+=s.n[1][l];cc+=gb.m[l]*s.p[0][l]*s.p[1][l];}
 printf("  x0=%.3f x1=%.3f S=%.4f c=%.4f\n  mass",x0,x1,T(s,0,1)+T(s,1,0),cc);for(int l=2;l<K;l++)printf(" %.3f",gb.m[l]);
 for(int i=0;i<K;i++){printf("\n  type %d n:",i);for(int l=2;l<K;l++)printf(" %.3f",s.n[i][l]);printf("  p:");for(int l=2;l<K;l++)printf(" %.3f",s.p[i][l]);}
 printf("\n  ops");for(auto&o:gb.ops)if(o.amt>.001)printf(" (%d,%d,%.3f)",o.a,o.b,o.amt);puts("");}
