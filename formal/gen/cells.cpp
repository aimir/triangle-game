// prototype: cells in (p,q) with multipliers (w,w'); counts cells for each leaf
#include <bits/stdc++.h>
using namespace std; typedef double D;
static const int NK=6; static const D KE[NK]={0,.01,.05,.1,.15,.2},KV[NK]={0,.0036,.0235,.05,.07,.085};
static D eta(D x){if(x>=.2)return .085;if(x<=0)return 0;int i=0;while(x>KE[i+1])i++;return KV[i]+(KV[i+1]-KV[i])/(KE[i+1]-KE[i])*(x-KE[i]);}
struct Row{D eta,sig,om,lN,al[20],el[20],ga[20];};
static int m;static D ph[21];static D kap,nu;
static D bhi(int i){return i?ph[i-1]:1;} static D blo(int i){return ph[i];}
static D E(D a,D b){ if(a<=0||b>=a)return 0; if(b<=0)return a-b*1e9*0; return a-b-b*log(a/b);} 
// Lambda(w,q,s)=int_0^1 max(0,max_i(al_i-w-(el_i+s+q ga_i)/z))dz  exact by hull walk from z=1
static D Lam(const Row&r,D w,D q,D s){
  D h[20];for(int i=0;i<m;i++)h[i]=r.el[i]+s+q*r.ga[i];
  int c=-1;D v=0;for(int i=0;i<m;i++){D d=r.al[i]-w-h[i];if(d>v+1e-15){v=d;c=i;}}
  if(c<0)return 0;D z=1,S=0;int g=0;
  while(z>1e-12&&c>=0&&g++<50){D ac=r.al[c]-w,hc=h[c];D zb=hc/ac;int nx=-1; // crossing with 0
    for(int j=0;j<m;j++)if(r.al[j]<r.al[c]){D t=(hc-h[j])/(r.al[c]-r.al[j]);if(t>zb&&t<=z){zb=t;nx=j;}}
    if(zb<z)S+=ac*(z-zb)-(zb>0?hc*log(z/zb):0);z=zb;c=nx;}
  return S;}
static D W1(const Row&r,D w,D q,D s){return w+(r.om>0?s*s/(2*kap*r.om):(s>0?1e9:0))+Lam(r,w,q,s);}
static D Wsig(const Row&r,D w,D q){ // optimal sigma by bisection on h
  D h[20];for(int i=0;i<m;i++)h[i]=r.el[i]+q*r.ga[i];
  D lo=0,hi=1;D kw=kap*r.om;for(int k=0;k<44;k++){D x=(lo+hi)/2;D f=-1e300;for(int i=0;i<m;i++)f=max(f,r.al[i]*x-h[i]);D s=kw>0?min(-kw*log(x),r.lN):0;
    if(w*x-f+s>0)lo=x;else hi=x;}
  return kw>0?min(-kw*log((lo+hi)/2),r.lN):0;}
static D W(const Row&r,D w,D q){D s=Wsig(r,w,q);D v=W1(r,w,q,s);if(s>0)v=min(v,W1(r,w,q,0));return v;}
struct Cor{D K0,rho;};static vector<Cor> C[2][20];
static D sline(int sd,int i,D w){D s=-1e300;for(auto&c:C[sd][i])s=max(s,c.K0-2*c.rho*w);return s;}
static D T(const Row&r,int i,D z){return i==m-1?z:z-r.ga[i]*log(z);}
static Row R[2];static D yZ;
static D SCALE;
// objective part: side a cost: W_a(w,q)+max_f(q(T'_{i2}(f)+s'_{i2}(w'))-w f), q in{q1,q2}
static D val(int i,int i2,D p1,D p2,D q1,D q2,D w,D w2){
  D sa=sline(0,i,w),sb=sline(1,i2,w2);D A=-1e300,B=-1e300;
  bool pin=p2>1e17,qin=q2>1e17;
  D tf=-1e300;
  for(int k=0;k<2;k++){D q=k?q2:q1;if(k&&qin){for(int e=0;e<2;e++)if(T(R[1],i2,e?bhi(i2):blo(i2))+sb>0)return 1e6*(1+T(R[1],i2,e?bhi(i2):blo(i2))+sb);continue;}
    D Wa=W(R[0],w,q);for(int e=0;e<2;e++){D f=e?bhi(i2):blo(i2);A=max(A,Wa+q*(T(R[1],i2,f)+sb)-w*f);}}
  for(int k=0;k<2;k++){D p=k?p2:p1;if(k&&pin){for(int e=0;e<2;e++)if(T(R[0],i,e?bhi(i):blo(i))+sa>0)return 1e6*(1+T(R[0],i,e?bhi(i):blo(i))+sa);continue;}
    D Wb=W(R[1],w2,p);for(int e=0;e<2;e++){D g=e?bhi(i):blo(i);B=max(B,Wb+p*(T(R[0],i,g)+sa)-w2*g);}}
  return A+B;}
static D wmax[2];
static vector<D> G[2];
struct QV{vector<D> W;}; static map<D,vector<D>> memo[2];
static const vector<D>& WV(int sd,D q){auto it=memo[sd].find(q);if(it!=memo[sd].end())return it->second;vector<D> v;for(D w:G[sd])v.push_back(W(R[sd],w,q));return memo[sd][q]=v;}
static set<array<D,2>> used[2];static set<pair<D,int>> usedS[2];
static vector<vector<D>> SL[2];
struct Sol{D v,w,w2;};
static D comb(int i,int i2,D p1,D p2,D q1,D q2,D w,D w2,D Wa1,D Wa2,D Wb1,D Wb2,D sa,D sb){
  D f0=blo(i2),f1=bhi(i2),g0=blo(i),g1=bhi(i);
  D tf0=T(R[1],i2,f0)+sb,tf1=T(R[1],i2,f1)+sb,tg0=T(R[0],i,g0)+sa,tg1=T(R[0],i,g1)+sa;
  D pen=0;if(q2>1e17){pen+=1e6*max(0.,max(tf0,tf1)+1e-7);}if(p2>1e17)pen+=1e6*max(0.,max(tg0,tg1)+1e-7);
  D A=Wa1+max(q1*tf0-w*f0,q1*tf1-w*f1);if(q2<1e17)A=max(A,Wa2+max(q2*tf0-w*f0,q2*tf1-w*f1));
  D B=Wb1+max(p1*tg0-w2*g0,p1*tg1-w2*g1);if(p2<1e17)B=max(B,Wb2+max(p2*tg0-w2*g0,p2*tg1-w2*g1));
  return A+B+pen;}
static Sol opt(int i,int i2,D p1,D p2,D q1,D q2,D goal,bool refine){
  const vector<D>&a1=WV(0,q1),&a2=q2<1e17?WV(0,q2):a1,&b1=WV(1,p1),&b2=p2<1e17?WV(1,p2):b1;int n0=G[0].size(),n1=G[1].size();
  Sol best{1e300,0,0};int bx=0,by=0;
  for(int x=0;x<n0;x++)for(int y=0;y<n1;y++){D v=comb(i,i2,p1,p2,q1,q2,G[0][x],G[1][y],a1[x],a2[x],b1[y],b2[y],SL[0][i][x],SL[1][i2][y]);if(v<best.v){best={v,G[0][x],G[1][y]};bx=x;by=y;}}
  if(best.v<=goal||!refine)return best;
  // nested golden section over the whole range (convex problem)
  auto inner=[&](D w,D A1,D A2,D sa,D cut,Sol&bb){D a=0,b=1;const D gr=.6180339887;D x1=1-gr,x2=gr;
    auto f=[&](D u){D w2=wmax[1]*u*u*u;D v=comb(i,i2,p1,p2,q1,q2,w,w2,A1,A2,W(R[1],w2,p1),p2<1e17?W(R[1],w2,p2):0,sa,sline(1,i2,w2));if(v<bb.v)bb={v,w,w2};return v;};
    D v1=f(x1),v2=f(x2),r=min(v1,v2);for(int k=0;k<30&&bb.v>goal;k++){if(v1<v2){b=x2;x2=x1;v2=v1;x1=b-gr*(b-a);v1=f(x1);}else{a=x1;x1=x2;v1=v2;x2=a+gr*(b-a);v2=f(x2);}r=min(r,min(v1,v2));}return r;};
  auto outer=[&](D u){D w=wmax[0]*u*u*u;return inner(w,W(R[0],w,q1),q2<1e17?W(R[0],w,q2):0,sline(0,i,w),0,best);};
  D a=0,b=1;const D gr=.6180339887;D x1=1-gr,x2=gr,v1=outer(x1),v2=best.v<=goal?1e300:outer(x2);
  for(int k=0;k<30&&best.v>goal;k++){if(v1<v2){b=x2;x2=x1;v2=v1;x1=b-gr*(b-a);v1=outer(x1);}else{a=x1;x1=x2;v1=v2;x2=a+gr*(b-a);v2=outer(x2);}}
  return best;}
static long cells,leafc,totc=0,totu=0,tots=0;static int maxd;static D worst,GOAL;static string out;static int NG=30;static D LOWB=5;
static void rec(int i,int i2,D p1,D p2,D q1,D q2,int d){cells++;maxd=max(maxd,d);
  Sol r=opt(i,i2,p1,p2,q1,q2,GOAL,false);
  if(r.v>GOAL)r=opt(i,i2,p1,p2,q1,q2,GOAL,true);
  char buf[200];
  if(r.v<=GOAL){leafc++;for(D q:{q1,q2})if(q<1e17)used[0].insert({r.w,q});for(D q:{p1,p2})if(q<1e17)used[1].insert({r.w2,q});usedS[0].insert({r.w,i});usedS[1].insert({r.w2,i2});
    snprintf(buf,200,"L %.17g %.17g\n",r.w,r.w2);out+=buf;return;}
  if(d>30||cells>3000){printf("deep i=%d i2=%d p[%g,%g] q[%g,%g] v-y0=%g\n",i,i2,p1,p2,q1,q2,r.v-yZ);worst=max(worst,r.v-yZ);out+="FAIL\n";return;}
  auto mid=[&](D a,D b){D u=a/(a+1),t=b>1e17?1:b/(b+1);D k=(u+t)/2;D x=k/(1-k);D sc=x>64?1:x>4?16:256;D y=round(x*sc)/sc;if(y>a&&y<b)x=y;return x;};
  D pm=mid(p1,p2),qm=mid(q1,q2);
  D a1=opt(i,i2,p1,pm,q1,q2,GOAL,d>3).v,a2=opt(i,i2,pm,p2,q1,q2,GOAL,d>3).v,b1=opt(i,i2,p1,p2,q1,qm,GOAL,d>3).v,b2=opt(i,i2,p1,p2,qm,q2,GOAL,d>3).v;
  auto ex=[&](D v){return max(0.,v-GOAL);};bool sp=ex(a1)+ex(a2)<=ex(b1)+ex(b2);
  if(sp){snprintf(buf,200,"P %.17g\n",pm);out+=buf;rec(i,i2,p1,pm,q1,q2,d+1);rec(i,i2,pm,p2,q1,q2,d+1);}else{snprintf(buf,200,"Q %.17g\n",qm);out+=buf;rec(i,i2,p1,p2,q1,qm,d+1);rec(i,i2,p1,p2,qm,q2,d+1);}}
static void corners(D x,vector<array<D,3>>&E){E.push_back({0,0,1});E.push_back({x,0,1});E.push_back({x,x,1-x});vector<D>t={0,x};for(int i=1;i<NK;i++){if(KE[i]<x)t.push_back(KE[i]);if(1-KE[i]<x)t.push_back(1-KE[i]);}
  for(D u:t)for(int s=0;s<2;s++)E.push_back({u,s?u:0,eta(min(u,1-u))});}
static D MARG=4e-6;int main(int ac,char**av){FILE*F=fopen(av[1],"r");int only=ac>2?atoi(av[2]):-1;int mod=1,rem=0;if(ac>3)NG=atoi(av[3]);if(ac>4)LOWB=atof(av[4]);if(ac>6){mod=atoi(av[5]);rem=atoi(av[6]);}FILE*O=ac>7?fopen(av[7],"w"):0;auto num=[&](){D v;if(fscanf(F,"%lf",&v)!=1)exit(3);return v;};
  int nk=(int)num();for(int i=0;i<2*nk;i++)num();int leaf=0;
  function<void(D,D,D)> tree=[&](D a1,D b1,D w){D a2=a1+w,b2=b1+w;if(b1>=a2)return;D e2=max(b2,1-a1);if(e2<=1./256)return;if(1-a2-b2>eta(e2))return;
    // Lemma both
    auto Ph=[&](D d){D lo=0,hi=8;for(int k=0;k<60;k++){D x=(lo+hi)/2,r=0,t=x/2;for(int i=1;i<NK;i++){D u=min(t,KE[i]);if(u>KE[i-1])r+=(KV[i-1]+eta(u))/2*(u-KE[i-1]);}if(t>.2)r+=.085*(t-.2);if(4*r<=d*d)lo=x;else hi=x;}return hi;};
    if(Ph(1-a1)+Ph(1-b1)<1-eta(e2))return;
    char t[8];if(fscanf(F,"%7s",t)!=1)exit(4);if(t[0]=='S'){for(int i=0;i<2;i++)for(int j=0;j<2;j++)tree(a1+i*w/2,b1+j*w/2,w/2);return;}
    D r1=num();int full=(int)num();m=(int)num();for(int i=0;i<m-1;i++)ph[i]=num();ph[m-1]=0;
    for(int k=0;k<2;k++){Row&r=R[k];r.eta=num();r.sig=num();r.om=num();r.lN=num();for(int i=0;i<m;i++)r.al[i]=num();for(int i=0;i<m;i++)r.el[i]=num();for(int i=0;i<m-1;i++)r.ga[i]=num();r.ga[m-1]=0;}
    leaf++;if(only>=0&&leaf-1!=only)return;if((leaf-1)%mod!=rem)return;
    {D s=0;bool done=false;for(int i=0;i<NK-1&&!done;i++){if(r1>=KV[i+1])s+=(KV[i+1]-KV[i])*(KE[i+1]+KE[i]);else{D x=KE[i]+(r1-KV[i])*(KE[i+1]-KE[i])/(KV[i+1]-KV[i]);s+=(r1-KV[i])*(x+KE[i]);done=true;}}nu=s/r1;kap=r1*(1-exp(-1/r1));}
    D X[2]={full?1:a2,b2};
    for(int sd=0;sd<2;sd++){vector<array<D,3>>Ev;corners(X[sd],Ev);D rm=1;for(int i=0;i<m;i++){C[sd][i].clear();for(auto&c:Ev)C[sd][i].push_back({-R[sd].eta-R[sd].sig*c[0]+2*R[sd].om*(c[0]-c[1])-2*R[sd].al[i]*(1-c[1]-c[2])+2*R[sd].el[i]+2*nu*R[sd].lN,c[2]});}
      D km=0;for(int i=0;i<m;i++)for(auto&c:C[sd][i])if(c.rho>0){km=max(km,(c.K0+2)/(2*c.rho));}wmax[sd]=km+1;}
    auto Yq=[&](int sd,D lo,D hi,int mode){D r=-1e300;for(int k=0;k<=4000;k++){D x=lo+(hi-lo)*k/4000;D v=R[sd].eta*x+R[sd].sig*x*x/2+(mode==1?eta(x):mode==2?eta(1-x):0);r=max(r,v);}return r;};
    yZ=1-max(Yq(0,a1,a2,0)+Yq(1,b1,b2,1),Yq(0,a1,a2,2)+Yq(1,b1,b2,0));
    leafc=0;out="";for(int sd=0;sd<2;sd++){memo[sd].clear();used[sd].clear();usedS[sd].clear();G[sd].clear();G[sd].push_back(0);for(int k=0;k<NG;k++)G[sd].push_back(wmax[sd]*pow(2.,-(NG-1-k)*(log2(wmax[sd])+LOWB)/(NG-1)));SL[sd].assign(m,{});for(int i=0;i<m;i++)for(D w:G[sd])SL[sd][i].push_back(sline(sd,i,w));}cells=0;maxd=0;GOAL=yZ-MARG;worst=0;clock_t t0=clock();
    for(int i=0;i<m;i++)for(int j=0;j<m;j++)rec(i,j,0,1e18,0,1e18,0);if(O){fprintf(O,"LEAF %d %.17g\n%s",leaf-1,yZ,out.c_str());fflush(O);}
    printf("leaf %d [%g,%g]x[%g,%g] m=%d rho1=%g full=%d y0=%g cells=%ld leafcells=%ld used=%zu+%zu S=%zu+%zu depth=%d worst=%g wmax %g %g  %.1fs\n",leaf-1,a1,a2,b1,b2,m,r1,full,yZ,cells,leafc,used[0].size(),used[1].size(),usedS[0].size(),usedS[1].size(),maxd,worst,wmax[0],wmax[1],double(clock()-t0)/CLOCKS_PER_SEC);fflush(stdout);totc+=leafc;totu+=used[0].size()+used[1].size();tots+=usedS[0].size()+usedS[1].size();};
  tree(0,0,1);printf("TOTAL leafcells %ld used %ld S %ld\n",totc,totu,tots);}
