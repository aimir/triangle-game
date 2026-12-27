#include "pfluid.h"
// adversarial search: Maker schedule (masses + plays on type sets) against a Breaker rule. objective: max over time of star danger SD on sets with mean S>=S0, or S^F.
// args: beta K P rule lam h seed seconds S0 mmin
db clean_=.95;int chunks_=6;bool objS_=false;
// largest S of a pair type whose open mass at one end is >= 1e-3 (Maker wins in P iff this exceeds 1)
db maxopenS(const St&z){db T[KM][KM],r=0;z.Tm(T);for(int i=0;i<z.K;i++)for(int j=0;j<z.K;j++)if(z.m[j]*z.W[i][j]>=1e-3)r=max(r,T[i][j]+T[j][i]);return r;}
struct Sch{int K;vector<db>lm;vector<Pl>p;};mt19937_64 R;db U(){return (R()>>11)*0x1p-53;}db G(){static normal_distribution<db>g;return g(R);}
db TK0=0;db beta_,lam_,S0_,mmin_;int rule_;
struct St2:St{};
db objective(const St&s,db S0){db T[KM][KM];s.Tm(T);db o[KM],df[KM];int c,se[KM];db best=-9;for(int i=0;i<s.K;i++){s.SD(i,T,o,c,se,df);for(int x=0;x<c;x++){db A=0,B=0,Q=0;for(int k=0;k<s.K;k++)if(se[x]>>k&1){Q+=s.m[k]*s.W[i][k]*T[k][i];A+=s.m[k]*s.W[i][k];B+=s.m[k]*s.W[i][k]*(T[i][k]+T[k][i]);}if(A>=.02&&B/A>=S0&&B/A<=.8&&Q/A>=TK0)best=max(best,o[x]);}}return best;}
void masses(const Sch&c,db*m){db s=0;for(int i=0;i<c.K;i++)s+=exp(c.lm[i]);for(int i=0;i<c.K;i++)m[i]=max(mmin_,exp(c.lm[i])/s);s=0;for(int i=0;i<c.K;i++)s+=m[i];for(int i=0;i<c.K;i++)m[i]/=s;}
db ev(const Sch&c,db h,bool pr=false){db m[KM];masses(c,m);St s;s.init(c.K,beta_,m);s.rule=rule_;s.lam=lam_;s.clean=clean_;s.chunks=chunks_;s.stopSD=!objS_;db best=-9;s.hook=[&](const St&z){best=max(best,objS_?maxopenS(z):objective(z,S0_));};for(auto&p:c.p){s.play(p.A,p.B,p.amt,h);
  if(pr){printf(" play %x-%x %.4f: obj %.4f SDmax %.4f(i%d K%x) maxS %.3f lev",p.A,p.B,p.amt,best,s.maxSD,s.sdi,s.sdK,s.maxS);for(int i=0;i<s.K;i++)printf(" %.3f",s.level(i));puts("");}}
 if(pr){printf(" m");for(int i=0;i<c.K;i++)printf(" %.5f",m[i]);puts("\n F");for(int i=0;i<c.K;i++){for(int j=0;j<c.K;j++)printf(" %.2f/%.2f",s.F[i][j],s.W[i][j]);puts("");}}
 return best;}
Sch rnd(int K,int P){Sch c;c.K=K;for(int i=0;i<K;i++)c.lm.push_back(U()<.5?-U()*2:-U()*8);for(int i=0;i<P;i++){Pl p;p.A=U()<.6?1<<(R()%K):1+R()%((1<<K)-1);p.B=U()<.5?1<<(R()%K):1+R()%((1<<K)-1);p.amt=U()*U()*.7;c.p.push_back(p);}return c;}
Sch mut(Sch c){int n=1+R()%3;while(n--){db u=U();int i=R()%c.p.size();if(u<.3)c.lm[R()%c.K]+=G()*(U()<.5?.1:1);else if(u<.6)c.p[i].amt=min(1.,max(1e-4,c.p[i].amt*exp(G()*(U()<.5?.1:.7))));else if(u<.7)c.p[i].A=max(1,(int)(c.p[i].A^(1<<(R()%c.K))));else if(u<.8)c.p[i].B=max(1,(int)(c.p[i].B^(1<<(R()%c.K))));else if(u<.86){int j=R()%c.p.size();swap(c.p[i],c.p[j]);}else if(u<.93){Sch t=rnd(c.K,1);c.p[i]=t.p[0];}else c.p[i].amt=1e-4;}return c;}
Sch seedsch(string a){Sch c;vector<db>m;auto&p=c.p;
 if(a=="attack3"){db mI=.1694,mJ=.0482,pI=.6438,pJ=.7863,mk=.005,x=.62,mi=5e-3;m={mi,mi,mI,mk,mk,mJ,mk,mk,0};for(int z=0;z<2;z++){int b=2+3*z;db P=z?pJ:pI,t0=1-P;db l1=min(P,1-(t0+(x-t0)*.25)),l2=min(P,1-(t0+(x-t0)*.75));p.push_back({7<<b,0x100,l2});p.push_back({3<<b,0x100,l1-l2});p.push_back({1<<b,0x100,P-l1});}for(int z=0;z<2;z++){int b=2+3*z;db P=z?pJ:pI,t0=1-P;p.push_back({1<<z,1<<b,t0});p.push_back({1<<z,2<<b,(x-t0)/2});p.push_back({1<<z,4<<b,(x-t0)/2});}}
 if(a=="v1"){m={.33894,.02217,.00499,0};p={{2,9,.0422},{2,1,.1213},{7,6,.3444}};}
 if(a=="v2"){m={.02099,.24065,.04380,.00498,0};p={{1,0x1b,.0461},{3,1,.0115},{0xc,1,.0463},{9,4,.9594},{8,0x1c,.0194},{0xc,5,.0001},{0xe,9,.6389}};}
 if(a=="v3"){m={.32886,.16484,.34067,0};p={{2,6,.0001},{2,8,.2239},{7,8,.0001},{5,8,1.2}};}
 if(a=="v6"){m={.04668,.01469,.00498,0};p={{0xc,6,.0477},{8,6,.1185},{8,4,.0978}};}
 if(a=="v4"){m={.07895,.15482,.33067,.21669,0};p={{8,13,.0001},{2,1,.0885},{6,4,.0001},{4,2,.2920},{10,2,1.2}};}
 if(a=="KL"){m={5e-3,.5,.3,0};p={{2,12,.25},{1,2,.7}};}
 if(a=="KLKL"){m={.01,.01,.25,.25,.2,0};p={{4,16|32,.3},{8,16|32,.3},{1,4,.8},{2,8,.8}};}
 if(a=="macro"){m={5e-3,5e-3,.02,.02,.81,0};p={{4|8|16,4|8|16,.05},{1,4,.6},{8|16,8|16,.05},{2,8,.6}};}
 if(a=="steer"){m={.03,.03,.464,0};p={{1,4,.268},{2,4,.268},{1,1,.2},{2,2,.2},{1,8,.6},{2,8,.6}};}
 db t=0;for(int i=0;i+1<(int)m.size();i++)t+=m[i];m.back()=1-t;c.K=m.size();for(db x:m)c.lm.push_back(log(x));return c;}
int main(int c,char**v){beta_=atof(v[1]);int K=atoi(v[2]),P=atoi(v[3]);rule_=atoi(v[4]);lam_=atof(v[5]);db h=atof(v[6]);R.seed(atoi(v[7]));db sec=atof(v[8]);S0_=atof(v[9]);mmin_=atof(v[10]);if(c>11)TK0=atof(v[11]);if(c>13)clean_=atof(v[13]);if(c>14)chunks_=atoi(v[14]);if(c>15)objS_=atoi(v[15]);string sn=c>12?v[12]:"";auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<db>(chrono::steady_clock::now()-t0).count();};
 Sch B;db bv=-99;long ne=0;int rs=0;while(el()<sec){Sch C;db cv=-99;for(int i=0;i<(sn.size()?1:30);i++){Sch t=sn.size()?seedsch(sn):rnd(K,P);if(sn.size()&&rs)for(int z=0;z<min(rs,6);z++)t=mut(t);db e=min(ev(t,h),ev(t,h/2));ne+=2;if(e>cv)cv=e,C=t;}int fail=0;db tT=.01;while(fail<400&&el()<sec){Sch t=mut(C);db e=ev(t,h);ne++;if(e>cv+1e-7&&(e=min(e,min(ev(t,h/2),ev(t,h/4))),ne+=3,e>cv+1e-7)){cv=e;C=t;fail=0;}else{fail++;if(e>cv-tT*U()*U()*U()){}} if(cv>bv){bv=cv;B=C;}}rs++;}
 db e2=ev(B,h/2),e4=ev(B,h/4);printf("beta %.4f K %d P %d rule %d seed %s evals %ld restarts %d best %.4f half %.4f quarter %.4f (star: %.4f)\n",beta_,K,P,rule_,v[7],ne,rs,bv,e2,e4,2/beta_);ev(B,h/2,true);}
