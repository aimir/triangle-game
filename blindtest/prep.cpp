// Idealised position (not reached by play here): r stars K_i at level x0 with disjoint partner sets J_i, all K_i closed to the bulk, K_i-K_j and a-K_i open, a fresh.
// Then a plays K_1, K_2, ... (level s_i each). Which S can a reach against the rule from here on?   usage: prep beta eta r mK ma seconds seed     env GAM TH X0
#include "bsim.h"
static double env(const char*n,double d){const char*s=getenv(n);return s?atof(s):d;}
const int N=32;typedef Sim<N,double> SM;static SM s;
int main(int c,char**v){Par p;p.be=atof(v[1]);p.eta=atof(v[2]);int r=atoi(v[3]);db mK=atof(v[4]),ma=atof(v[5]),sec=atof(v[6]);mt19937_64 R(atoi(v[7]));p.gam=env("GAM",0);p.th=env("TH",1);p.fmax=4;db ze=sqrt(1-2/p.be),x0=env("X0",1-ze);
 const int K=2*r+1;Plan P;P.K=K;db rest=1-r*mK-ma;auto U=[&]{return uniform_real_distribution<db>(0,1)(R);};auto N01=[&]{return normal_distribution<db>(0,1)(R);};
 vector<db>w(r,1.),lv(r,.02);
 auto ev=[&](db h,bool pr){db sw=0;for(db x:w)sw+=x;P.m.assign(K,0);for(int i=0;i<r;i++)P.m[i]=rest*w[i]/sw,P.m[r+i]=mK;P.m[2*r]=ma;p.h=h;s.init(P,p);db wk=max(0.,1-p.be*(x0-x0*x0/2));if(wk<1e-9)wk=0;
  for(int i=0;i<r;i++){for(int j=0;j<r;j++)s.H[r+i][j]=s.H[j][r+i]=wk;s.D[r+i][i]=s.D[i][r+i]=x0/P.m[i];}
  for(int i=0;i<r;i++){s.curplay=i;vector<pair<int,int>>q={{r+i,2*r}};db left=lv[i]/mK;long it=0;while(left>1e-12&&!q.empty()&&it++<1000000){db rm=s.rates(q,true);if(s.r.S>1)return s.r.S;rm=max(rm,p.be*max(mK,ma));db dd=min(min(left,h/rm),p.fmax*h/.05*p.eta/(p.be*max(mK,ma)));s.apply(q,dd);left-=dd;if(s.H[r+i][2*r]<=p.thr)q.clear();}
   if(pr){s.WS();printf(" a x K%d %.4f: S_aK",i,lv[i]);for(int j=0;j<r;j++)printf(" %.3f(%.2f)",s.S[2*r][r+j],s.H[2*r][r+j]);puts("");}}
  s.WS();s.note();return s.r.S;};
 db f=ev(.05,false);auto t0=chrono::steady_clock::now();long ne=0;while(chrono::duration<db>(chrono::steady_clock::now()-t0).count()<sec){auto w0=w,l0=lv;int k=1+R()%3;while(k--){int i=R()%r;if(U()<.5)w[i]=max(.01,w[i]*exp(.4*N01()));else lv[i]=min(.5,max(1e-4,lv[i]*exp(.5*N01())));}db e=ev(.05,false);ne++;if(e>=f&&isfinite(e))f=e;else w=w0,lv=l0;}
 printf("beta %g eta %g r %d mK %g ma %g gam %g: S-1 start %.4f best %.4f  steps/5 %.4f steps/20 %.4f evals %ld\n",p.be,p.eta,r,mK,ma,p.gam,x0-1,f-1,ev(.01,false)-1,ev(.0025,getenv("VERB"))-1,ne);
}
