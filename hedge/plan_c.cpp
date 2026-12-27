// The host plan of excess/massopt.py against either rule.  args: beta mass rule a0 seed seconds step AP TZ
#include "sim_c.h"
struct Res{D S,xi,xj,w,neg;string s;};
// the plan of excess/massopt.py: hosts R^I, R^J on bulk, then I and J on their hosts in order of decreasing level
Res plan(D b,D mi,V q,int rule,D a0,int L,D h){D mI=q[0],mJ=q[1],pI=q[2],pJ=q[3],mk=q[4],keep=q[5],x=q[6];
 V m={0,mi,mi,mI};for(int k=0;k<L;k++)m.push_back(mk/L);m.push_back(mJ);for(int k=0;k<L;k++)m.push_back(mk/L);D s=0;for(D z:m)s+=z;m[0]=1-s;Res r{-1,0,0,0,0,""};if(m[0]<.3)return r;
 Sim M(b,m,rule,a0);D t0[2];int ba[2]={3,4+L};D P[2]={pI,pJ};
 for(int z=0;z<2;z++){D p=P[z];V goal={p},cur(L+1,0.);for(int k=0;k<L;k++)goal.push_back(min(p,1.001-(1-p+k*(x-1+p)/L)));bool go=true;
  while(go){go=false;for(int a=0;a<=L;a++)if(cur[a]<goal[a]-1e-12){go=true;D dl=min(h,goal[a]-cur[a]);if(M.play(ba[z]+a,0,dl,keep))cur[a]+=dl;else goal[a]=cur[a];}}t0[z]=1-p;}
 for(int z=0;z<2;z++){bool ok=true;for(int k=0;k<=L&&ok;k++){D l=k==0?t0[z]:(x-t0[z])/L;int n=ceil(l/h);for(int t=0;t<n&&ok;t++)ok=M.play(1+z,ba[z]+k,l/n,0);}}
 for(int k=0;k<M.K;k++){r.xi+=m[k]*M.d[1][k];r.xj+=m[k]*M.d[2][k];}r.S=M.T(1,2)+M.T(2,1);r.w=M.W[1][2];r.neg=M.neg;char bf[200];sprintf(bf,"nu(R^I) %.3f nu(R^J) %.3f W(R^I,J) %.3f hedges %.3f",M.nu[3],M.nu[4+L],M.W[3][2],M.hed);r.s=bf;return r;}
int main(int c,char**a){D b=atof(a[1]),mi=atof(a[2]);int rule=atoi(a[3]);D a0=atof(a[4]);int seed=atoi(a[5]);D tl=atof(a[6]),h=c>7?atof(a[7]):.002;if(c>8)AP=atof(a[8]);if(c>9)TZ=atoi(a[9]);mt19937 g(seed);normal_distribution<D> no;uniform_real_distribution<D> un;
 V q={.17,.05,.61,.77,.004+3*sqrt(mi),min(.3,.03+3*sqrt(mi)),.55};Res f=plan(b,mi,q,rule,a0,5,h);D sg=.2;int n=0;clock_t t=clock();
 while((clock()-t)/(D)CLOCKS_PER_SEC<tl){V z=q;for(auto&x:z)if(un(g)<.5)x*=exp(sg*no(g));z[2]=min(z[2],.95);z[3]=min(z[3],.95);z[5]=min(z[5],.6);z[6]=min(max(z[6],max(1-z[2],1-z[3])+.01),.98);Res r=plan(b,mi,z,rule,a0,5,h);n++;if(r.S>f.S){f=r;q=z;}else if(n%50==0)sg=max(.03,sg*.9);}
 printf("beta %.4f mass %.0e rule %d a0 %.2f: best S %.4f (x %.3f %.3f, W_IJ %.4f, neg %.0e) %s evals %d q",b,mi,rule,a0,f.S,f.xi,f.xj,f.w,f.neg,f.s.c_str(),n);for(D x:q)printf(" %.4f",x);puts("");}
