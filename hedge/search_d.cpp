// Free-form Maker search: random masses, random sequence of plays, local improvement.  Goal: largest typical S = T_i(j)+T_j(i) of a pair with W_ij > 0.02.
// args: beta rule a0 K steps minmass seed seconds AP TZ CT
#include "sim_c.h"
struct G{V lm;vector<array<int,2>> p;V len;vector<int> ty;};
static D HS=getenv("STEP")?atof(getenv("STEP")):.02; // step inside the search
int K;D b,a0,mn,CT=0;int rule,OBJ=1; // CT > 0: only two-sided pairs count, i.e. min(T_i(j),T_j(i)) >= CT (smaller ones are penalised)
D eval(const G&g,D h,bool pr=false){V m(K);D s=0;for(int i=0;i<K;i++)s+=m[i]=exp(g.lm[i]);for(auto&x:m)x=max(x/s,mn);s=0;for(D x:m)s+=x;for(auto&x:m)x/=s;Sim M(b,m,rule,a0);M.log=pr;
 for(size_t t=0;t<g.p.size();t++){int i=g.p[t][0],j=g.p[t][1];if(m[i]>m[j])swap(i,j);/* length = level of the smaller side */int n=max(1,(int)ceil(g.len[t]/h));for(int r=0;r<n;r++)if(!M.play(i,j,g.len[t]/n,g.ty[t]?2.:0.))break;if(M.neg<-.02)return -9;D B0=0;for(int p=0;p<K;p++)for(int q=p;q<K;q++)if(M.W[p][q]>.02)B0=max(B0,M.T(p,q)+M.T(q,p));if(B0>1.03){if(pr)printf("  S>1 after play %d\n",(int)t);break;}}
 // OBJ 2: leftover of i = max over h of 2/b*(open mass on which T_i >= h) - (1-h)^2 ; > 0 means that a star continued at i outlives level 1
 // OBJ 3: highest level x_i of a type with nu_i >= CT that still has open partners
 if(OBJ==3){D B=-9;int bi=0;for(int i=0;i<K;i++)if(M.U(i)>1e-3){D e=M.X[i]-5*max(0.,CT-M.nu[i]);if(e>B)B=e,bi=i;}
  if(pr){printf("  type %d X %.3f nu %.3f U %.3f Y %.3f masses",bi,M.X[bi],M.nu[bi],M.U(bi),M.Y(bi));for(D x:m)printf(" %.5f",x);printf("\n  schedule");for(size_t t=0;t<g.p.size();t++)if(g.len[t]>1e-3)printf(" (%d,%d,%.3f%s)",g.p[t][0],g.p[t][1],g.len[t],g.ty[t]?"t":"");printf("\n  levels");for(int i=0;i<K;i++)printf(" %.3f/%.3f",M.X[i],M.nu[i]);printf("\n");}return B;}
 if(OBJ==2){D B=-9;int bi=0;for(int i=0;i<K;i++){D x=0,M0=0;for(int k=0;k<K;k++)x+=m[k]*M.d[i][k];if(x<.1)continue;D E=-9;for(int l=0;l<K;l++){D th=M.T(i,l);if(th<.1||th>1)continue;M0=0;for(int k=0;k<K;k++)if(M.T(i,k)>=th-1e-9&&M.T(i,k)+M.T(k,i)<1)M0+=m[k]*M.W[i][k];E=max(E,2/b*M0-(1-th)*(1-th));}if(E>B)B=E,bi=i;}
  if(pr){printf("  leftover type %d masses",bi);for(D x:m)printf(" %.5f",x);printf("\n  schedule");for(size_t t=0;t<g.p.size();t++)if(g.len[t]>1e-3)printf(" (%d,%d,%.3f%s)",g.p[t][0],g.p[t][1],g.len[t],g.ty[t]?"t":"");printf("\n  levels");for(int i=0;i<K;i++){D x=0;for(int k=0;k<K;k++)x+=m[k]*M.d[i][k];printf(" %.3f/%.3f",x,M.nu[i]);}printf("  U %.4f W",M.U(bi));for(int k=0;k<K;k++)printf(" %.3f",M.W[bi][k]);printf(" T");for(int k=0;k<K;k++)printf(" %.3f",M.T(bi,k));printf("  neg %.0e\n",M.neg);}return B;}
 D B=0;int bi=0,bj=0;for(int i=0;i<K;i++)for(int j=i;j<K;j++)if(M.W[i][j]>.02){D p1=M.T(i,j),p2=M.T(j,i),S=p1+p2-5*max(0.,CT-min(p1,p2));if(S>B)B=S,bi=i,bj=j;}
 if(pr){printf("  pair %d %d masses",bi,bj);for(D x:m)printf(" %.5f",x);printf("\n  schedule");for(size_t t=0;t<g.p.size();t++)if(g.len[t]>1e-3)printf(" (%d,%d,%.3f%s)",g.p[t][0],g.p[t][1],g.len[t],g.ty[t]?"t":"");printf("\n  levels");for(int i=0;i<K;i++){D x=0;for(int k=0;k<K;k++)x+=m[k]*M.d[i][k];printf(" %.3f/%.3f",x,M.nu[i]);}printf("  neg %.0e\n",M.neg);}
 return B;}
int main(int c,char**a){b=atof(a[1]);rule=atoi(a[2]);a0=atof(a[3]);K=atoi(a[4]);int N=atoi(a[5]);mn=atof(a[6]);mt19937 g(atoi(a[7]));D tl=atof(a[8]);if(c>9)AP=atof(a[9]);if(c>10)TZ=atoi(a[10]);if(c>11)CT=atof(a[11]);if(c>12)OBJ=atoi(a[12]);normal_distribution<D> no;uniform_real_distribution<D> un;
 auto ri=[&](int n){return (int)(un(g)*n);};G best;D bs=-9;clock_t t0=clock();auto el=[&]{return (clock()-t0)/(D)CLOCKS_PER_SEC;};int runs=0;
 int PL=atoi(getenv("PLAN")?getenv("PLAN"):"0");G P0;if(PL){ifstream f("plans.txt");string l;for(int z=0;z<PL;z++)getline(f,l);istringstream q(l);int k,n0;q>>k>>n0;K=k;N=max(N,n0+3);P0.lm.resize(K);for(auto&z:P0.lm){q>>z;z=log(z);}P0.p.assign(N,{0,1});P0.len.assign(N,0);P0.ty.assign(N,0);for(int t=0;t<n0;t++)q>>P0.p[t][0]>>P0.p[t][1]>>P0.len[t]>>P0.ty[t];
  if(getenv("REPLAY")){printf("%.4f / %.4f",eval(P0,.001),eval(P0,.0005));return 0;}}
 while(el()<tl){G x;x.lm.resize(K);for(auto&z:x.lm)z=un(g)*log(mn);x.lm[0]=0;x.p.resize(N);x.len.resize(N);x.ty.resize(N);for(int t=0;t<N;t++){x.p[t]={ri(K),ri(K)};x.len[t]=un(g)*.6;x.ty[t]=ri(4)==0;}
  if(K==9&&N>=12&&ri(2)){ // start from the host plan: 0 bulk, 1,2 final, 3-5 hosts of 1, 6-8 hosts of 2
   D k=exp(-3-3*un(g)),f=exp(-6-4*un(g)),pI=.45+.5*un(g),pJ=.45+.5*un(g),e=.5+.4*un(g);x.lm={log(.8),log(f),log(f),log(.05+.2*un(g)),log(k),log(k),log(.05+.1*un(g)),log(k),log(k)};int t=0;
   auto ad=[&](int i,int j,D l,int ty){if(t<N){x.p[t]={i,j};x.len[t]=l;x.ty[t]=ty;t++;}};
   for(int z=0;z<2;z++){D p=z?pJ:pI;int h=z?6:3;ad(h,0,p,0);ad(h+1,0,min(p,p),0);ad(h+2,0,min(p,p-(e-1+p)/2),0);}
   for(int z=0;z<2;z++){D p=z?pJ:pI;int h=z?6:3;ad(1+z,h,1-p,0);ad(1+z,h+1,max(0.,e-1+p)/2,0);ad(1+z,h+2,max(0.,e-1+p)/2,0);}
   for(;t<N;t++)x.len[t]=0;}
  if(K==8&&N>=12&&ri(4)){ // "drain" plan: 0 = M1 (bulk), 1 = M0, 2 = c (raised on M1), 3 = X (final star), 4-6 = hosts in M0 of falling level, 7 = second c
   D L=.4+.35*un(g),y0=.1+.4*un(g),m0=(1-L)*(1-L);x.lm={log(1-m0),log(m0*un(g)),log(.3*exp(-4*un(g))),log(.3*exp(-7*un(g))),log(m0*.5*un(g)+1e-3),log(m0*.5*un(g)+1e-3),log(m0*.5*un(g)+1e-3),log(.2*exp(-4*un(g)))};int t=0;
   auto ad=[&](int i,int j,D l,int ty){if(t<N){x.p[t]={i,j};x.len[t]=l;x.ty[t]=ty;t++;}};
   ad(2,0,L*(.5+.5*un(g)),0);ad(7,0,.5*un(g),0);ad(4,0,.5,0);ad(5,0,.35,0);ad(6,0,.2,0);ad(3,2,y0,0);ad(3,7,.4*un(g),0);ad(3,4,.15,0);ad(3,5,.15,0);ad(3,6,.15,0);ad(3,1,.3,0);ad(3,0,.1*un(g),0);
   for(;t<N;t++)x.len[t]=0;}
  if(PL){x=P0;if(runs){D e=.3*un(g);for(auto&z:x.lm)z+=e*2*no(g);for(int t=0;t<N;t++)if(x.len[t]>0)x.len[t]=min(1.2,max(0.,x.len[t]+e*.3*no(g)));}}
  D f=eval(x,HS);int bad=0;D sg=.5;while(bad<400&&el()<tl){G y=x;int nm=1+ri(3);for(int r=0;r<nm;r++){int t=ri(N),q=ri(6);if(q==0)y.lm[ri(K)]+=sg*2*no(g);else if(q<=2)y.len[t]=min(1.2,max(0.,y.len[t]+sg*.4*no(g)));else if(q==3)y.p[t]={ri(K),ri(K)};else if(q==4){int u=ri(N);swap(y.p[t],y.p[u]);swap(y.len[t],y.len[u]);swap(y.ty[t],y.ty[u]);}else y.ty[t]^=1;}
   D v=eval(y,HS);if(v>f+1e-5){f=v;x=y;bad=0;}else{bad++;if(bad%100==0)sg*=.6;}}
  runs++;D v=eval(x,min(HS,.004));if(v>bs){D w=eval(x,.001);if(w>bs){bs=w;best=x;}}}
 printf("beta %.3f rule %d a0 %.2f K %d N %d min mass %.0e seed %s CT %.2f: best S %.4f (runs %d, step .001; at .0005: %.4f)\n",b,rule,a0,K,N,mn,a[7],CT,bs,runs,eval(best,.0005));eval(best,.001,true);}
