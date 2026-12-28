// local search. usage: opt beta obj seconds seed Kmax out [start plan]   obj 0: violation of (T); 1: S at an open pair (H>.001) minus (1-zeta); 
#include <bits/stdc++.h>
using namespace std;typedef double db;const int KM=20;db be;int OBJ;double SB=getenv("SB")?atof(getenv("SB")):.01;double SMIN=getenv("SMIN")?atof(getenv("SMIN")):0;
struct Plan{int K;vector<db>m;struct P{int A,B;db q;};vector<P>p;};
struct St{db D[KM][KM],H[KM][KM];};
struct Ev{int a,b;db dD;int st;};
db run0(const Plan&P,db h){static thread_local vector<Ev>ev;static thread_local vector<St>hist;ev.clear();hist.clear();int K=P.K;const db*m=P.m.data();static thread_local St s,w;for(int i=0;i<K;i++)for(int j=0;j<K;j++)s.D[i][j]=0,s.H[i][j]=1;db best=(OBJ==3||OBJ==7)?-9:-1,z=sqrt(1-2/be);
 static thread_local int pi[KM*KM],pj[KM*KM];static thread_local db r[KM*KM];
 for(auto&q:P.p){int n=0;for(int i=0;i<K;i++)for(int j=i;j<K;j++)if((((q.A>>i&1)&&(q.B>>j&1))||((q.A>>j&1)&&(q.B>>i&1)))&&s.H[i][j]>0)pi[n]=i,pj[n]=j,n++;
  db left=q.q;int it=0;while(left>1e-12&&n&&it++<4000){
   auto Sx=[&](const St&s,int i,int j){db t=0;for(int k=0;k<K;k++)t+=m[k]*(s.D[i][k]*s.H[k][j]+s.D[j][k]*s.H[k][i]);return t;};
   auto apply=[&](St&s,const St&g,db dd){ // rates from g, applied to s
     static thread_local db f[KM][KM];for(int i=0;i<K;i++)for(int j=0;j<K;j++)f[i][j]=0;
     for(int t=0;t<n;t++){int a=pi[t],b=pj[t];for(int k=0;k<K;k++){db u=be*m[a]*g.D[a][k]*dd;f[k][b]+=u;f[b][k]+=u;}if(a!=b)for(int k=0;k<K;k++){db u=be*m[b]*g.D[b][k]*dd;f[k][a]+=u;f[a][k]+=u;}}
     for(int t=0;t<n;t++){int a=pi[t],b=pj[t];db nh=max(0.,s.H[a][b]-be*max(0.,1-Sx(g,a,b))*dd);s.H[a][b]=s.H[b][a]=nh;s.D[a][b]+=dd;if(a!=b)s.D[b][a]+=dd;}
     for(int i=0;i<K;i++)for(int j=0;j<K;j++)if(f[i][j]!=0)s.H[i][j]*=exp(-f[i][j]);};
   db rm=1e-9;for(int t=0;t<n;t++){int a=pi[t],b=pj[t];db S=Sx(s,a,b);if(OBJ==1&&s.H[a][b]>1e-3)best=max(best,S-1+z);r[t]=be*max(0.,1-S);rm=max(rm,max(r[t],be*max(m[a],m[b])));
     }
   {db mx=0;for(int k=0;k<K;k++){for(int t=0;t<n;t++)mx=max(mx,max(m[pi[t]]*s.D[pi[t]][k],m[pj[t]]*s.D[pj[t]][k]));}rm=max(rm,be*mx);}
   db dd=min(left,h/rm);for(int t=0;t<n;t++)if(r[t]>0)dd=min(dd,max(h/rm*.01,s.H[pi[t]][pj[t]]/r[t]*1.0001));if(OBJ==7){hist.push_back(s);for(int t=0;t<n;t++)ev.push_back({pi[t],pj[t],dd,(int)hist.size()-1});}w=s;apply(w,s,dd/2);apply(s,w,dd);
   left-=dd;int n2=0;for(int t=0;t<n;t++)if(s.H[pi[t]][pj[t]]>1e-6){pi[n2]=pi[t];pj[n2]=pj[t];n2++;}else s.H[pi[t]][pj[t]]=s.H[pj[t]][pi[t]]=0;n=n2;}
  for(int i=0;i<K;i++)for(int j=i;j<K;j++){db S=0,W=0;for(int k=0;k<K;k++)S+=m[k]*(s.D[i][k]*s.H[k][j]+s.D[j][k]*s.H[k][i]),W+=m[k]*s.H[i][k]*s.H[j][k];
   if(OBJ==0&&S>=SMIN){db x=S>1?W-1+be/2:W-1+be*(S-S*S/2);best=max(best,x);}else if(OBJ==4){db sa=0,sb=0;for(int k=0;k<K;k++)sa+=m[k]*s.D[i][k]*s.H[k][j],sb+=m[k]*s.D[j][k]*s.H[k][i];if(min(sa,sb)>=SMIN&&s.H[i][j]>1e-3)best=max(best,S-1+z);}else if(OBJ==3){db sa=0,sb=0;for(int k=0;k<K;k++)sa+=m[k]*s.D[i][k]*s.H[k][j],sb+=m[k]*s.D[j][k]*s.H[k][i];if(min(sa,sb)>=SMIN&&S<1)best=max(best,(W-1+be*(S-S*S/2))/(be*sa*sb));}else if(OBJ==1&&s.H[i][j]>1e-3)best=max(best,S-1+z);}
 }
 if(OBJ==7){best=-9;static thread_local db La[KM][KM];for(int i=0;i<K;i++)for(int j=0;j<K;j++)La[i][j]=0; // La[a][b]: wasted threats of b w.r.t. a
  for(auto&e:ev)for(int r=0;r<2;r++){int b=r?e.b:e.a,c=r?e.a:e.b;if(r&&e.a==e.b)break;const St&g=hist[e.st];for(int a=0;a<K;a++){db t=0,fc=s.H[a][c];for(int j=0;j<K;j++)t+=m[j]*g.D[c][j]*g.H[b][j]*max(0.,fc-s.H[a][j]);La[a][b]+=t*m[c]*e.dD;}}
  for(int a=0;a<K;a++)for(int b=a;b<K;b++){db v[2],sab[2];for(int r=0;r<2;r++){int A=r?b:a,B=r?a:b;db sa=0,sb=0,x=0,y=0,wa=0;for(int k=0;k<K;k++)sa+=m[k]*s.D[A][k]*s.H[B][k],sb+=m[k]*s.D[B][k]*s.H[A][k],x+=m[k]*s.D[A][k],y+=m[k]*s.D[B][k],wa+=m[k]*s.H[A][k];db P=x-sa,Q=y-sb,ea=1-wa-be*(x-x*x/2);v[r]=sb*(sa-Q)+P*(1-x)+P*P/2+ea/be-La[A][B];sab[0]=sa;sab[1]=sb;if(sa<Q)v[r]=1e9;}
   db S=sab[0]+sab[1];if(S<SMIN||min(sab[0],sab[1])<SB)continue;best=max(best,-max(v[0],v[1])/(sab[0]*sab[1]));}}
 return best;}
db run(const Plan&P,db h,db thr=-9){db e=run0(P,h);if(e<thr)return e;return min(e,min(run0(P,h/3.3),run0(P,h/8)));}
Plan rd(istream&f){Plan P;f>>P.K;P.m.resize(P.K);for(db&x:P.m)f>>x;string a,b;db q;while(f>>a>>b>>q)P.p.push_back({(int)stoul(a,0,16),(int)stoul(b,0,16),q});return P;}
int main(int c,char**v){be=atof(v[1]);OBJ=atoi(v[2]);db sec=atof(v[3]);int KX=atoi(v[5]);mt19937_64 g(atoi(v[4]));auto U=[&]{return uniform_real_distribution<db>(0,1)(g);};
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<db>(chrono::steady_clock::now()-t0).count();};
 auto norm=[&](Plan&P){db s=0;for(db&x:P.m)x=max(x,1e-7),s+=x;for(db&x:P.m)x/=s;};
 auto rs=[&](int K){int A=0;while(!A){db p=U()<.7?1.2/K:.5;for(int i=0;i<K;i++)if(U()<p)A|=1<<i;}return A;};
 auto structured=[&]{Plan P;int n=2+g()%max(1,KX-6);db t=pow(10,-3*U()-.3),gg=.4+.6*U();int nc=1+g()%2;P.K=n+2*nc+2;while(P.K>KX){n--;P.K--;}for(int i=0;i<n;i++)P.m.push_back((1-t)*pow(gg,i)+1e-9);db s=0;for(db x:P.m)s+=x;for(db&x:P.m)x*=(1-t)/s;for(int i=0;i<2*nc;i++)P.m.push_back(t/2/nc);P.m.push_back(1e-6);P.m.push_back(1e-6);
  int CK=((1<<2*nc)-1)<<n;for(int i=0;i<n;i++)P.p.push_back({CK,1<<i,9});int C=((1<<nc)-1)<<n;P.p.push_back({1<<(P.K-2),C,9*U()});P.p.push_back({1<<(P.K-1),CK&~C,9*U()});norm(P);return P;};
 auto rnd=[&]{if(U()<.6)return structured();Plan P;P.K=3+g()%(KX-3);for(int i=0;i<P.K;i++)P.m.push_back(pow(U(),U()<.5?1:6)+1e-6);norm(P);int n=2+g()%8;for(int i=0;i<n;i++)P.p.push_back({rs(P.K),rs(P.K),U()<.3?9:U()*2});return P;};
 auto mut=[&](Plan P){int n=1+(U()<.4)+(U()<.2);while(n--){db r=U();int N=P.p.size();if(r<.3){int i=g()%P.K;P.m[i]*=exp((U()-.5)*(U()<.3?3:.3));norm(P);}else if(r<.6){int i=g()%N;P.p[i].q=min(50.,max(.001,P.p[i].q*exp((U()-.5)*(U()<.3?3:.3))));}else if(r<.72){int i=g()%N;int&X=(g()&1)?P.p[i].A:P.p[i].B;if(U()<.7)X^=1<<(g()%P.K);else X=rs(P.K);if(!X)X=1<<(g()%P.K);}else if(r<.8&&N<24){Plan::P q={rs(P.K),rs(P.K),U()<.3?9:U()};if(U()<.5)q=P.p[g()%N];P.p.insert(P.p.begin()+g()%(N+1),q);}else if(r<.86&&N>1)P.p.erase(P.p.begin()+g()%N);else if(r<.9&&N>1){int i=g()%(N-1);swap(P.p[i],P.p[i+1]);}else if(P.K<KX&&r<.95){int i=g()%P.K,b=P.K;db z=.2+.6*U();P.m.push_back(P.m[i]*z);P.m[i]*=1-z;bool seq=U()<.5;vector<Plan::P>np;for(auto q:P.p){bool ia=q.A>>i&1,ib=q.B>>i&1;if(seq&&(ia!=ib)){np.push_back(q);if(ia)q.A=1<<b;else q.B=1<<b;np.push_back(q);}else{if(ia)q.A|=1<<b;if(ib)q.B|=1<<b;np.push_back(q);}}if(np.size()<28)P.p=np;P.K++;norm(P);}
   else if(P.K>3){int i=g()%P.K;vector<Plan::P>np;auto rm=[&](int A){int lo=A&((1<<i)-1),hi=A>>(i+1);return lo|(hi<<i);};for(auto q:P.p){q.A=rm(q.A);q.B=rm(q.B);if(q.A&&q.B)np.push_back(q);}if(np.empty())continue;P.p=np;P.m.erase(P.m.begin()+i);P.K--;norm(P);}}return P;};
 db h=.04;Plan G;db glob=-9;if(c>7){ifstream f(v[7]);G=rd(f);glob=run(G,h);}
 long ne=0;int rst=0;auto save=[&]{ofstream o(v[6]);o<<setprecision(12)<<G.K;for(db x:G.m)o<<" "<<x;o<<"\n";for(auto&q:G.p)o<<hex<<q.A<<" "<<q.B<<dec<<" "<<q.q<<"\n";};
 while(el()<sec){Plan P;db f;if(c>7&&(rst%2==0)){P=G;f=glob;}else{P=rnd();f=run(P,h);for(int i=0;i<20;i++){Plan Q=rnd();db e=run(Q,h);ne++;if(e>f)f=e,P=Q;}}
  int fail=0;db f0=f;while(fail<600&&el()<sec){Plan Q=mut(P);db e=run(Q,h,f);ne++;if(e>=f){if(e>f+1e-3*fabs(f)+1e-12)fail=0;else fail++;f=e;P=Q;}else fail++;}rst++;if(f>glob&&run(P,h/4)> (OBJ==3||OBJ==7?glob:glob*.98)){glob=f;G=P;save();}}
 printf("beta %.4f obj %d restarts %d evals %ld best %.4e fine %.4e\n",be,OBJ,rst,ne,glob,run(G,h/10));save();}
