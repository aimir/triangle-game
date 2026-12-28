// local search. usage: opt beta obj seconds seed Kmax out [start plan]   obj 0: violation of (T); 1: S at an open pair (H>.001) minus (1-zeta); 
#include <bits/stdc++.h>
using namespace std;typedef double db;const int KM=20;db be;int OBJ;double SMIN=getenv("SMIN")?atof(getenv("SMIN")):0;
struct Plan{int K;vector<db>m;struct P{int A,B;db q;};vector<P>p;};
struct St{db D[KM][KM],H[KM][KM];};

int RULE=getenv("RULE")?atoi(getenv("RULE")):0;double TAU=getenv("TAU")?atof(getenv("TAU")):.3;double ETA=getenv("ETA")?atof(getenv("ETA")):.003;double LAM=getenv("LAM")?atof(getenv("LAM")):-1;
bool VERB=false;double MMIN=getenv("MMIN")?atof(getenv("MMIN")):1e-7;
db run0(const Plan&P,db h){int K=P.K;const db*m=P.m.data();static thread_local St s,w;for(int i=0;i<K;i++)for(int j=0;j<K;j++)s.D[i][j]=0,s.H[i][j]=1;db best=(OBJ==5||OBJ==6)?-9:-1,z=sqrt(1-2/be);
 static thread_local int pi[KM*KM],pj[KM*KM];static thread_local db r[KM*KM];static thread_local db f[KM][KM],c[KM][KM],rho[KM][KM];
 for(auto&q:P.p){int n=0;for(int i=0;i<K;i++)for(int j=i;j<K;j++)if((((q.A>>i&1)&&(q.B>>j&1))||((q.A>>j&1)&&(q.B>>i&1)))&&s.H[i][j]>1e-3)pi[n]=i,pj[n]=j,n++;
  db left=q.q;int it=0;while(left>1e-12&&n&&it++<20000000){
   auto Sx=[&](const St&s,int i,int j){db t=0;for(int k=0;k<K;k++)t+=m[k]*(s.D[i][k]*s.H[k][j]+s.D[j][k]*s.H[k][i]);return t;};
   auto rates=[&](const St&g){ // fills f (forced exponent rate), c (free closing rate)
     for(int i=0;i<K;i++)for(int j=0;j<K;j++)f[i][j]=c[i][j]=0;
     db def[KM];if(RULE)for(int i=0;i<K;i++){db x=0,W=0;for(int k=0;k<K;k++)x+=m[k]*g.D[i][k],W+=m[k]*g.H[i][k];def[i]=W-1+be*(x-x*x/2);}
     if(RULE&&RULE<100)for(int i=0;i<K;i++)for(int j=i;j<K;j++){db u=0;if(RULE==1)u=1;else if(RULE==2){for(int k=0;k<K;k++){db d=g.D[i][k]-g.D[j][k];u+=m[k]*d*d;}u=exp(-u/(TAU*TAU));}else if(RULE==3){for(int k=0;k<K;k++)u+=m[k]*g.D[i][k]*g.D[j][k];u=TAU+u;}else{db a=0,b=0;for(int k=0;k<K;k++)u+=m[k]*g.D[i][k]*g.D[j][k],a+=m[k]*g.D[i][k]*g.D[i][k],b+=m[k]*g.D[j][k]*g.D[j][k];u=(TAU*TAU+u)/sqrt((TAU*TAU+a)*(TAU*TAU+b));u=pow(max(u,0.),RULE==4?1:RULE);}rho[i][j]=rho[j][i]=u;}
     db mx=1e-9;
     static thread_local db V[KM][KM],E[KM][KM],sg[KM][KM];db Zt=0;
     if(RULE>=100){db vm=-9;for(int i=0;i<K;i++)for(int j=i;j<K;j++){db S=0,W=0;for(int k=0;k<K;k++)S+=m[k]*(g.D[i][k]*g.H[k][j]+g.D[j][k]*g.H[k][i]),W+=m[k]*g.H[i][k]*g.H[j][k];S=min(S,1.);E[i][j]=E[j][i]=W-1+be*(S-S*S/2);sg[i][j]=sg[j][i]=1-S;vm=max(vm,E[i][j]);}
      for(int i=0;i<K;i++)for(int j=0;j<K;j++)E[i][j]=exp((E[i][j]-vm)/ETA);db Vm=0;
      for(int u=0;u<K;u++)for(int v=u;v<K;v++){db t=0;for(int b=0;b<K;b++)t+=m[b]*(E[u][b]*(g.H[v][b]+be*sg[u][b]*g.D[v][b])+E[v][b]*(g.H[u][b]+be*sg[v][b]*g.D[u][b]));V[u][v]=t;if(g.H[u][v]>1e-3)Vm=max(Vm,t);}
      if(Vm<=0)Vm=1;for(int u=0;u<K;u++)for(int v=u;v<K;v++){db t=g.H[u][v]>1e-9?pow(V[u][v]/Vm,TAU)*g.H[u][v]:0;V[u][v]=V[v][u]=t;Zt+=t*m[u]*m[v]*(u==v?.5:1);}}
     for(int t=0;t<n;t++){int a=pi[t],b=pj[t];for(int k=0;k<K;k++){db u=be*m[a]*g.D[a][k];f[k][b]+=u;f[b][k]+=u;}if(a!=b)for(int k=0;k<K;k++){db u=be*m[b]*g.D[b][k];f[k][a]+=u;f[a][k]+=u;}
      db S=Sx(g,a,b),M=be*max(0.,1-S)*(a==b?.5:1); // times m_a m_b = mass of free claims
      if(!RULE){c[a][b]+=be*max(0.,1-S);if(a!=b)c[b][a]=c[a][b];}
      else if(RULE>=100){db T=M*m[a]*m[b];if(Zt>1e-300)for(int u=0;u<K;u++)for(int v=0;v<K;v++)c[u][v]+=T*V[u][v]/Zt;}
      else{db lam=LAM>=0?LAM:1/(1+exp(-(def[a]-def[b])/ETA));for(int e=0;e<2;e++){int u=e?b:a,v=e?a:b;db L=e?1-lam:lam;db Z=0;for(int k=0;k<K;k++)Z+=m[k]*g.H[u][k]*rho[k][v];if(Z<1e-12)continue;
        for(int k=0;k<K;k++){db x=L*M*m[v]*g.H[u][k]*rho[k][v]/Z;if(k==u)c[u][u]+=2*x;else c[u][k]+=x,c[k][u]+=x;}}}}
     for(int i=0;i<K;i++)for(int j=0;j<K;j++){mx=max(mx,f[i][j]+c[i][j]);if(RULE&&g.H[i][j]>2e-3)mx=max(mx,h/.4*c[i][j]/g.H[i][j]);}return mx;};
   if(OBJ==1)for(int t=0;t<n;t++){db S=Sx(s,pi[t],pj[t]);best=max(best,S-1);}
   db rm=rates(s);for(int t=0;t<n;t++)rm=max(rm,be*max(m[pi[t]],m[pj[t]]));db dd=min(left,h/rm);if(RULE>=1){db q=0;for(int t=0;t<n;t++)q=max(q,max(m[pi[t]],m[pj[t]]));dd=min(dd,(h/.05)*ETA/(be*q));}
   auto apply=[&](St&s,db dd){for(int t=0;t<n;t++){int a=pi[t],b=pj[t];s.D[a][b]+=dd;if(a!=b)s.D[b][a]+=dd;}for(int i=0;i<K;i++)for(int j=0;j<K;j++)s.H[i][j]=RULE?(s.H[i][j]>1e-9?s.H[i][j]*exp(-f[i][j]*dd-min(50.,c[i][j]*dd/s.H[i][j])):0.):max(0.,s.H[i][j]*exp(-f[i][j]*dd)-c[i][j]*dd);};
   w=s;apply(w,dd/2);rates(w);apply(s,dd);
   left-=dd;int n2=0;for(int t=0;t<n;t++)if(s.H[pi[t]][pj[t]]>1e-3){pi[n2]=pi[t];pj[n2]=pj[t];n2++;}n=n2;}
  db big=-9;int bi=0,bj=0;db bS=0;for(int i=0;i<K;i++)for(int j=i;j<K;j++){db S=0,W=0;for(int k=0;k<K;k++)S+=m[k]*(s.D[i][k]*s.H[k][j]+s.D[j][k]*s.H[k][i]),W+=m[k]*s.H[i][k]*s.H[j][k];
   db v=-9;if(OBJ==0)v=S>1?W-1+be/2:W-1+be*(S-S*S/2);else if(s.H[i][j]>1e-3)v=S-1;if(v>big)big=v,bi=i,bj=j,bS=S;}
  best=max(best,big);if(VERB){printf("%x x %x %.4f: %.5f at %d%d S %.4f | x",q.A,q.B,q.q,big,bi,bj,bS);for(int i=0;i<K;i++){db x=0,W=0;for(int k=0;k<K;k++)x+=m[k]*s.D[i][k],W+=m[k]*s.H[i][k];printf(" %.3f/%.3f",x,W);}puts("");}
 }return best;}
db run(const Plan&P,db h,db thr=-9){db e=run0(P,h);if(e<thr)return e;return min(e,run0(P,h/4));}
Plan rd(istream&f){Plan P;f>>P.K;P.m.resize(P.K);for(db&x:P.m)f>>x;string a,b;db q;while(f>>a>>b>>q)P.p.push_back({(int)stoul(a,0,16),(int)stoul(b,0,16),q});return P;}
int main(int c,char**v){be=atof(v[1]);OBJ=atoi(v[2]);db sec=atof(v[3]);int KX=atoi(v[5]);mt19937_64 g(atoi(v[4]));auto U=[&]{return uniform_real_distribution<db>(0,1)(g);};
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<db>(chrono::steady_clock::now()-t0).count();};
 auto norm=[&](Plan&P){db s=0;for(db&x:P.m)x=max(x,MMIN),s+=x;for(db&x:P.m)x/=s;};
 auto rs=[&](int K){int A=0;while(!A){db p=U()<.7?1.2/K:.5;for(int i=0;i<K;i++)if(U()<p)A|=1<<i;}return A;};
 auto structured=[&]{Plan P;int n=2+g()%max(1,KX-6);db t=pow(10,-3*U()-.3),gg=.4+.6*U();int nc=1+g()%2;P.K=n+2*nc+2;while(P.K>KX){n--;P.K--;}for(int i=0;i<n;i++)P.m.push_back((1-t)*pow(gg,i)+1e-9);db s=0;for(db x:P.m)s+=x;for(db&x:P.m)x*=(1-t)/s;for(int i=0;i<2*nc;i++)P.m.push_back(t/2/nc);P.m.push_back(1e-6);P.m.push_back(1e-6);
  int CK=((1<<2*nc)-1)<<n;for(int i=0;i<n;i++)P.p.push_back({CK,1<<i,9});int C=((1<<nc)-1)<<n;P.p.push_back({1<<(P.K-2),C,9*U()});P.p.push_back({1<<(P.K-1),CK&~C,9*U()});norm(P);return P;};
 auto rnd=[&]{if(U()<.6)return structured();Plan P;P.K=3+g()%(KX-3);for(int i=0;i<P.K;i++)P.m.push_back(pow(U(),U()<.5?1:6)+1e-6);norm(P);int n=2+g()%8;for(int i=0;i<n;i++)P.p.push_back({rs(P.K),rs(P.K),U()<.3?9:U()*2});return P;};
 auto mut=[&](Plan P){int n=1+(U()<.4)+(U()<.2);while(n--){db r=U();int N=P.p.size();if(r<.3){int i=g()%P.K;P.m[i]*=exp((U()-.5)*(U()<.3?3:.3));norm(P);}else if(r<.6){int i=g()%N;P.p[i].q=min(50.,max(.001,P.p[i].q*exp((U()-.5)*(U()<.3?3:.3))));}else if(r<.72){int i=g()%N;int&X=(g()&1)?P.p[i].A:P.p[i].B;if(U()<.7)X^=1<<(g()%P.K);else X=rs(P.K);if(!X)X=1<<(g()%P.K);}else if(r<.8&&N<24){Plan::P q={rs(P.K),rs(P.K),U()<.3?9:U()};if(U()<.5)q=P.p[g()%N];P.p.insert(P.p.begin()+g()%(N+1),q);}else if(r<.86&&N>1)P.p.erase(P.p.begin()+g()%N);else if(r<.9&&N>1){int i=g()%(N-1);swap(P.p[i],P.p[i+1]);}else if(P.K<KX&&r<.95){int i=g()%P.K,b=P.K;db z=.2+.6*U();P.m.push_back(P.m[i]*z);P.m[i]*=1-z;bool seq=U()<.5;vector<Plan::P>np;for(auto q:P.p){bool ia=q.A>>i&1,ib=q.B>>i&1;if(seq&&(ia!=ib)){np.push_back(q);if(ia)q.A=1<<b;else q.B=1<<b;np.push_back(q);}else{if(ia)q.A|=1<<b;if(ib)q.B|=1<<b;np.push_back(q);}}if(np.size()<28)P.p=np;P.K++;norm(P);}
   else if(P.K>3){int i=g()%P.K;vector<Plan::P>np;auto rm=[&](int A){int lo=A&((1<<i)-1),hi=A>>(i+1);return lo|(hi<<i);};for(auto q:P.p){q.A=rm(q.A);q.B=rm(q.B);if(q.A&&q.B)np.push_back(q);}if(np.empty())continue;P.p=np;P.m.erase(P.m.begin()+i);P.K--;norm(P);}}return P;};
 db h=getenv("HH")?atof(getenv("HH")):.05;if(sec<=0){ifstream f(v[6]);Plan P=rd(f);for(db h:{.01,.0025,.0005})printf("h %.4f value %.5f\n",h,run0(P,h));VERB=true;if(sec<0)run0(P,.0025);return 0;}Plan G;db glob=-9;if(c>7){ifstream f(v[7]);G=rd(f);glob=run(G,h);}
 long ne=0;int rst=0;auto save=[&]{ofstream o(v[6]);o<<setprecision(12)<<G.K;for(db x:G.m)o<<" "<<x;o<<"\n";for(auto&q:G.p)o<<hex<<q.A<<" "<<q.B<<dec<<" "<<q.q<<"\n";};
 while(el()<sec){Plan P;db f;if(c>7&&(rst%2==0)){P=G;f=glob;}else{P=rnd();f=run(P,h);for(int i=0;i<20;i++){Plan Q=rnd();db e=run(Q,h);ne++;if(e>f)f=e,P=Q;}}
  int fail=0;db f0=f;while(fail<600&&el()<sec){Plan Q=mut(P);db e=run(Q,h,f);ne++;if(e>=f){if(e>f+1e-3*fabs(f)+1e-12)fail=0;else fail++;f=e;P=Q;}else fail++;}rst++;if(f>glob&&run(P,h/4)> (OBJ==3?glob:glob*.98)){glob=f;G=P;save();}}
 printf("beta %.4f obj %d restarts %d evals %ld best %.4e fine %.4e\n",be,OBJ,rst,ne,glob,run(G,h/10));save();}
