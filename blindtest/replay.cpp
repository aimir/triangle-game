// usage: replay plan beta eta [rule pw gam thr] ; prints value at steps .05 .01 .0025 (.0005 with FINE=1), VERB=1 state after each play
#include "bsim.h"
int main(int c,char**v){ifstream f(v[1]);Plan P=readplan(f);Par p;if(getenv("TAU"))p.tau=atof(getenv("TAU"));if(getenv("TH"))p.th=atof(getenv("TH"));if(getenv("FMAX"))p.fmax=atof(getenv("FMAX"));p.be=atof(v[2]);p.eta=atof(v[3]);if(c>4)p.rule=atoi(v[4]);if(c>5)p.pw=atoi(v[5]);if(c>6)p.gam=atof(v[6]);if(c>7)p.thr=atof(v[7]);
 if(getenv("PA"))gPA=atoi(getenv("PA")),gPB=atoi(getenv("PB"));db sm=getenv("SM")?atof(getenv("SM")):.05;
 vector<db>hs={.05,.01,.0025};if(getenv("FINE"))hs.push_back(.0005);if(getenv("H1"))hs={atof(getenv("H1"))};
 for(db h:hs){p.h=h;auto t0=chrono::steady_clock::now();Res r=simulate(P,p,1e9,.5,sm,true);printf("h %.4f S-1 %+.5f (pair %d,%d play %d) viol(S>=.5) %+.5f S-1 halves>=SM %+.5f viol %+.5f all pairs %+.5f steps %ld  %.3fs   star %+.5f\n",h,r.S-1,r.pi,r.pj,r.pt,r.viol,r.dual-1,r.dviol,r.vall,r.steps,chrono::duration<db>(chrono::steady_clock::now()-t0).count(),-sqrt(1-2/p.be));}
 if(getenv("VERB")){p.h=.01;static Sim<32> s;s.run(P,p,1e9,[&](Sim<32>&s,int t){int bi=0,bj=0;db b=-1;for(int i=0;i<s.K;i++)for(int j=i;j<s.K;j++)if(s.H[i][j]>p.thr&&s.S[i][j]>b)b=s.S[i][j],bi=i,bj=j;
   db vm=-9;int vi=0,vj=0;for(int i=0;i<s.K;i++)for(int j=i;j<s.K;j++){db t=min(1.,s.S[i][j]);db x=s.W[i][j]-1+p.be*(t-t*t/2);if(x>vm)vm=x,vi=i,vj=j;}
   if(gPA>=0){int i=gPA,j=gPB;db a=0;for(int k=0;k<s.K;k++)a+=s.m[k]*s.D[i][k]*s.H[k][j];db t=min(1.,s.S[i][j]);printf("[%d,%d: halves %.3f %.3f W %.3f H %.3f viol %+.4f] ",i,j,a,s.S[i][j]-a,s.W[i][j],s.H[i][j],s.W[i][j]-1+p.be*(t-t*t/2));}
   printf("%x x %x %.4g: open S %.4f at %d,%d | viol %.5f at %d,%d | x/w",P.p[t].A,P.p[t].B,P.p[t].q,b,bi,bj,vm,vi,vj);for(int i=0;i<s.K;i++){db x=0,w=0;for(int k=0;k<s.K;k++)x+=s.m[k]*s.D[i][k],w+=s.m[k]*s.H[i][k];printf(" %.3f/%.3f",x,w);}puts("");
   if(atoi(getenv("VERB"))>1)for(int i=0;i<s.K;i++){for(int j=0;j<s.K;j++)printf(" %.3f",s.H[i][j]);printf("   |");for(int j=0;j<s.K;j++)printf(" %.3f",s.D[i][j]*s.m[j]);puts("");}});}
}
