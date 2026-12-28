#include "dp2.h"
mt19937_64 G(1);db U(){return (G()>>11)*0x1p-53;}db Ga(){static normal_distribution<db>n;return n(G);}
struct Seg{int a,b;db lv;};   // play a x b, lv = level gained by the lighter-side cells: density = lv/max(m_a,m_b)
// Breaker's parameters: per segment and per half of it: shares on ZZ, ZF, FF
struct Tr{db s;vector<Seg>g;};
db SS(const Env&e,const db*m,int i,int j){db t=0;for(int k=0;k<2;k++)t+=m[k]*(e.d[i][k]*e.F[k][j]+e.d[j][k]*e.F[k][i]);return t;}
// returns min slack (mass units) over the check points and both stars; det: prints
db evalB(const Tr&T,const vector<db>&q,Star&S,db be,int det=0,db cut=-9){Env e;e.s=T.s;e.be=be;for(int a=0;a<2;a++)for(int b=0;b<2;b++)e.F[a][b]=1,e.d[a][b]=0;db m[2]={T.s,1-T.s};db best=9;int qi=0;
 for(auto&g:T.g){db D=g.lv/max(m[g.a],m[g.b]);bool dead=false;for(int half=0;half<2;half++){const db*w=&q[qi];qi+=3;db W=w[0]+w[1]+w[2];if(dead)continue;const int ns=12;
   for(int t=0;t<ns;t++){if(e.F[g.a][g.b]<=0){dead=true;break;}db sv=SS(e,m,g.a,g.b);if(sv>=1)return -1;db dd=D/2/ns,E=m[g.a]*m[g.b]*(g.a==g.b?.5:1)*dd,B=be*(1-sv)*E;
     db cost[3]={m[0]*m[0]/2,m[0]*m[1],m[1]*m[1]/2},c[3];db*f[3]={&e.F[0][0],&e.F[0][1],&e.F[1][1]};{int rp=g.a+g.b;db av=B*w[rp]/W,nd=cost[rp]**f[rp];if(av>=nd){db ga=nd/av;B*=ga;dd*=ga;}}db left=B;for(int r=0;r<3;r++){c[r]=min(B*w[r]/W,cost[r]**f[r]);left-=c[r];}
     for(int r=0;r<3&&left>1e-15;r++){db z=min(left,cost[r]**f[r]-c[r]);c[r]+=z;left-=z;}
     for(int r=0;r<3;r++){*f[r]=max(0.,*f[r]-c[r]/cost[r]);if(*f[r]<1e-9)*f[r]=0;}e.F[1][0]=e.F[0][1];
     e.d[g.a][g.b]+=dd;if(g.a!=g.b)e.d[g.b][g.a]+=dd;}
   S.solve(e);db s0=m[1]*S.slack(m[0]*e.d[0][0],m[1]*e.d[0][1],e.F[0][0],e.F[0][1]),s1=m[1]*S.slack(m[0]*e.d[1][0],m[1]*e.d[1][1],e.F[1][0],e.F[1][1]);
   db s2=m[1]*S.slack(0,0,1,1);
   if(det)printf("  after %d%d half %d: d %.3f %.3f %.3f F %.3f %.3f %.3f slack Z-star %.4f F-star %.4f fresh %.4f\n",g.a,g.b,half,e.d[0][0],e.d[0][1],e.d[1][1],e.F[0][0],e.F[0][1],e.F[1][1],s0,s1,s2);
   best=min(best,min(s2,min(s0,s1)));if(best<cut&&!det)return best;}}
 return best;}
db optB(const Tr&T,Star&S,db be,int tries,vector<db>&bq){int n=T.g.size()*6;db bv=-9;if(getenv("LOCAL")){vector<db>q(n,0.);int i=0;for(auto&g:T.g)for(int h=0;h<2;h++,i+=3)q[i+(g.a+g.b)]=1;bq=q;return evalB(T,q,S,be);}
 auto run=[&](const vector<db>&q){db v=evalB(T,q,S,be,0,bv);if(v>bv){bv=v;bq=q;return true;}return false;};
 for(int c=0;c<3;c++){vector<db>q(n,.02);for(int i=c;i<n;i+=3)q[i]=1;run(q);}{vector<db>q(n,.02);int i=0;for(auto&g:T.g)for(int h=0;h<2;h++,i+=3)q[i+(g.a+g.b)]=1;run(q);}
 for(int t=0;t<tries;t++){vector<db>q=bq;if(t<tries/3)for(auto&x:q)x=pow(U(),2)+1e-4;else{int k=1+G()%3;while(k--){int i=G()%n;q[i]=min(1.,max(1e-4,q[i]*exp(Ga())+.05*Ga()*(U()<.5)));}}run(q);}
 return bv;}
