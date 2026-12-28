// Layered attack. Types: 0 = u (tiny star), 1 = v (tiny), 2 = A (mass alpha), 3.. = n layers of the bulk.
// Order: A x layer_i with density dens_i (all layers, several rounds, so that they rise together); v x A; u on the layers one after the other.
// Value: S at the open pair (u,v) or at any open pair (largest). Hill climbing over alpha, layer masses, densities, amounts.
// args: beta n rule h seed seconds alpha tiny [par] [phi0]
#include "asim.h"
mt19937_64 E;db U(){return (E()>>11)*0x1p-53;}db Gs(){static normal_distribution<db>n;return n(E);}
int n,rule_;db beta_,par_=1,phi_=0,tiny;struct C{db la,yv,rounds;vector<db>lm,de,am;};
db ev(const C&c,db h,bool pr=false,db*uv=0){int K=3+n;db m[KM];m[0]=m[1]=tiny;m[2]=exp(c.la);db s=0;for(int i=0;i<n;i++)s+=exp(c.lm[i]);for(int i=0;i<n;i++)m[3+i]=exp(c.lm[i])/s*(1-m[2]-2*tiny);
 Sim q;q.init(K,beta_,m);q.rule=rule_;q.par=par_;q.phi0=phi_;q.thr=tiny*.4;static int ky=getenv("KEY")?atoi(getenv("KEY")):0;q.key_=ky;static int R=getenv("ROUNDS")?atoi(getenv("ROUNDS")):8;
 for(int r=0;r<R;r++)for(int i=0;i<n;i++){db a=c.de[i]/R*m[3+i];/* level of A gained */ if(a>1e-7)q.play(4,1<<(3+i),a,h);}
 db s0=q.maxS;q.play(2,4,c.yv,h/4);db s1=q.maxS;for(int i=0;i<n;i++){q.play(1,1<<(3+i),c.am[i],h);if(pr)printf("  u on layer %d (mass %.4f, density to A %.3f): level u %.4f  F_uA %.3f rho_uA %.3f  S_uv %.4f maxS %.4f (%d,%d)\n",i,m[3+i],q.d[2][3+i],q.level(0),q.F[0][2],q.R[0][2],q.FF(0,1)>0?q.S(0,1):-1,q.maxS,q.wi,q.wj);}
 if(pr)printf("  alpha %.4f level A %.3f level v %.4f  S after A %.3f after v %.3f\n",m[2],q.level(2),q.level(1),s0,s1);if(uv)*uv=q.FF(0,1)>0?q.S(0,1):0;return q.maxS;}
int main(int ac,char**v){beta_=atof(v[1]);n=atoi(v[2]);rule_=atoi(v[3]);db h=atof(v[4]);E.seed(atoi(v[5]));db sec=atof(v[6]),al=atof(v[7]);tiny=atof(v[8]);if(ac>9)par_=atof(v[9]);if(ac>10)phi_=atof(v[10]);
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<db>(chrono::steady_clock::now()-t0).count();};C B;db bv=-1;long ne=0;int rs=0;
 while(el()<sec){C c;c.la=log(al)+.2*Gs();c.yv=al*(.7+.4*U());for(int i=0;i<n;i++){db f=(n-i-.5)/n;c.lm.push_back(log(2*f/n)+.1*Gs());c.de.push_back(i<n-2?.4+.3*U():.6*f*U());c.am.push_back(1.3);}
  if(getenv("DESIGN")){ // hand design: layer 0 not joined to A, layers 1..n-f-1 with density D, f thin last layers with falling density
   db a=al*exp(.2*Gs()),D=.6+.12*U(),lo=.7+.12*U(),F=.85,th=D*F*a;int f=max(2,n/2);c.la=log(a);c.yv=a*(.6+.2*U());int nc=n-1-f;c.lm.assign(n,0);c.de.assign(n,0);c.am.assign(n,1.3);
   c.lm[0]=log(1-lo*lo);for(int i=0;i<nc;i++)c.lm[1+i]=log((lo*lo-th*th)/nc),c.de[1+i]=D;for(int i=0;i<f;i++){db t1=th*(f-i)/f,t2=th*(f-i-1)/f;c.lm[1+nc+i]=log(max(1e-9,(t1*t1-t2*t2)));c.de[1+nc+i]=D*(f-i-.7)/f*(.7+.3*U());}}
  db cv=min(ev(c,h),min(ev(c,h/2),ev(c,h/4)));int fail=0;while(fail<500&&el()<sec){C d=c;int k=1+E()%3;while(k--){int i=E()%n;db u=U();if(u<.1)d.la=min(log(.4),d.la+.2*Gs());else if(u<.2)d.yv*=exp(.3*Gs());else if(u<.45)d.lm[i]+=.3*Gs();else if(u<.85)d.de[i]=max(0.,d.de[i]*exp(.3*Gs())+.02*Gs());else d.am[i]=U()<.5?1.3:d.am[i]*U();}
   db e=ev(d,h);ne++;if(e>cv+1e-6){e=min(e,min(ev(d,h/2),ev(d,h/4)));ne+=2;}if(e>cv+1e-6)cv=e,c=d,fail=0;else fail++;if(cv>1.2)break;}rs++;if(cv>bv)bv=cv,B=c;if(bv>1.2)break;}
 printf("beta %.4f layers %d rule %d par %.2f phi %.2f tiny %.4f seed %s: evals %ld restarts %d best S %.4f; h/2 %.4f h/4 %.4f h/8 %.4f (star %.4f)\n",beta_,n,rule_,par_,phi_,tiny,v[5],ne,rs,bv,ev(B,h/2),ev(B,h/4),ev(B,h/8),1-sqrt(max(0.,1-2/beta_)));ev(B,h/4,true);}
