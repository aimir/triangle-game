// Independent simulator of the fluid model (referee). Exact model ODE, RK4 in delta_ij with small steps; int v dt per step is taken from the
// integrated free closure rate. Usage: sim random seed secs | sim climb seed secs mode | sim test
#include <bits/stdc++.h>
using namespace std; typedef double D; typedef mt19937_64 R;
struct Play{int i,j; D len;};               // len = increase of x of the endpoint with the larger partner mass
struct Sch{int K; vector<D> m; D beta; vector<Play> p;};
struct Res{D ratio=1e9,gap=1e9,tie=1e9,S=0,Srel=0,minv=1e9,Smaxplayed=0; int who=-1; D x=0,kap=0; vector<vector<pair<D,D>>> rec; vector<vector<D>> W,d; vector<D> X;};
const int M=40; static D capW=0.1;
struct St{int K; D m[M],d[M][M],W[M][M];};
static D Sij(const St&s,int i,int j){D r=0;for(int k=0;k<s.K;k++)r+=s.m[k]*(s.d[i][k]*s.W[k][j]+s.d[j][k]*s.W[k][i]);return r;}
// derivative of W wrt delta_ij at state s ; dK_ab = sum_k m_k d(d_ak d_kb)
static D rhs(const St&s,int i,int j,D beta,D out[M][M]){
  int K=s.K; for(int a=0;a<K;a++)for(int b=0;b<K;b++)out[a][b]=0;
  auto add=[&](int p,int q){ // d delta_pq enters K_pb via k=q and K_ap via k=q
    for(int b=0;b<K;b++){out[p][b]+=s.m[q]*s.d[q][b]; out[b][p]+=s.m[q]*s.d[b][q];}};
  add(i,j); if(i!=j)add(j,i);
  for(int a=0;a<K;a++)for(int b=0;b<K;b++)out[a][b]*=-beta*s.W[a][b];
  D v=1-Sij(s,i,j); out[i][j]-=beta*v; if(i!=j)out[j][i]-=beta*v; return v;}
static D step(St&s,int i,int j,D beta,D h){ // RK4, returns int v d delta
  static thread_local D k1[M][M],k2[M][M],k3[M][M],k4[M][M]; int K=s.K; St t=s; D v1,v2,v3,v4;
  auto go=[&](D k[M][M],D c){t=s;t.d[i][j]+=c*h; if(i!=j)t.d[j][i]+=c*h; for(int a=0;a<K;a++)for(int b=0;b<K;b++)t.W[a][b]=s.W[a][b]+c*h*k[a][b];};
  v1=rhs(s,i,j,beta,k1);go(k1,.5);v2=rhs(t,i,j,beta,k2);go(k2,.5);v3=rhs(t,i,j,beta,k3);go(k3,1);v4=rhs(t,i,j,beta,k4);
  for(int a=0;a<K;a++)for(int b=0;b<K;b++)s.W[a][b]+=h/6*(k1[a][b]+2*k2[a][b]+2*k3[a][b]+k4[a][b]);
  s.d[i][j]+=h; if(i!=j)s.d[j][i]+=h; return h/6*(v1+2*v2+2*v3+v4);}
// (D*) with the worst e: threshold sets of small v. ratio=min 2V(a)/a^2 ; gap = min 2V(a)-a^2 ; tie=(ratio-1)/kappa
static void dstar(vector<pair<D,D>> r,D&ratio,D&x){sort(r.begin(),r.end(),[](auto&a,auto&b){return a.second<b.second;});D V=0,a=0;ratio=1e9;for(auto&q:r){V+=q.first*q.second;a+=q.first;if(a>1e-9)ratio=min(ratio,2*V/(a*a));}x=a;}
static Res run(const Sch&c,D h,bool keep=false){
  St s; s.K=c.K; for(int a=0;a<c.K;a++){s.m[a]=c.m[a];for(int b=0;b<c.K;b++){s.d[a][b]=0;s.W[a][b]=1;}}
  Res o; vector<vector<pair<D,D>>> rec(c.K); D bound=sqrt(2/c.beta);
  auto look=[&](){for(int a=0;a<c.K;a++)for(int b=a;b<c.K;b++)if(s.W[a][b]>1e-7){D q=Sij(s,a,b);o.S=max(o.S,q);}};
  for(auto&p:c.p){ int i=p.i,j=p.j; if(s.W[i][j]<=1e-9)continue; D mm=max(c.m[i],c.m[j]); D rem=p.len/mm;
    int cnt=0;
    while(rem>1e-14&&s.W[i][j]>1e-9){ // forced and free changes of every W at most ~capW per step (explicit RK4 is unstable otherwise)
      static thread_local D kt[M][M]; D vv=rhs(s,i,j,c.beta,kt),fr=0; for(int a=0;a<c.K;a++)for(int b=0;b<c.K;b++)if(s.W[a][b]>0)fr=max(fr,-kt[a][b]/s.W[a][b]-(((a==i&&b==j)||(a==j&&b==i))?c.beta*vv/s.W[a][b]:0));
      D dd=min({rem,h/mm,capW/(c.beta*max(vv,0.005)),capW/max(fr,1e-9)}); St s0=s; D V=step(s,i,j,c.beta,dd);
      if(s.W[i][j]<0){ D lo=0,hi=dd; for(int q=0;q<45;q++){D md=(lo+hi)/2;s=s0;step(s,i,j,c.beta,md);(s.W[i][j]<0?hi:lo)=md;} s=s0;V=step(s,i,j,c.beta,lo);dd=lo;s.W[i][j]=s.W[j][i]=0;rem=0; if(dd<=0)break;}
      rec[i].push_back({c.m[j]*dd,V/dd}); if(i!=j)rec[j].push_back({c.m[i]*dd,V/dd}); o.minv=min(o.minv,V/dd); rem-=dd; if(++cnt%8==0)look(); }
    look(); }
  o.Srel=o.S/bound;
  for(int a=0;a<c.K;a++)if(rec[a].size()){D r,x;dstar(rec[a],r,x);D kap=1-x; if(r<o.ratio)o.ratio=r; D t=(r-1)/max(kap,1e-3); if(t<o.tie){o.tie=t;o.who=a;o.x=x;o.kap=kap;}}
  // D* restricted to earlier times follows from the final time (extend e by 0), so only the final state is tested
  if(keep){o.rec=rec;o.W.assign(c.K,vector<D>(c.K));o.d=o.W;for(int a=0;a<c.K;a++)for(int b=0;b<c.K;b++){o.W[a][b]=s.W[a][b];o.d[a][b]=s.d[a][b];}}
  return o;}
static D U(R&g){return uniform_real_distribution<D>(0,1)(g);}
static Sch rnd(R&g){ Sch c; static const D bs[]={2,2,2,2,2.05,2.3,3,6}; c.beta=bs[g()%8]; c.K=1+g()%(U(g)<.2?16:7); c.m.resize(c.K); D sp=U(g)*5,t=0; for(auto&x:c.m){x=exp(-sp*U(g));t+=x;} for(auto&x:c.m)x/=t;
  int P=1+g()%60; D L=pow(10,-2.5*U(g)); int foc=U(g)<.6?int(g()%c.K):-1; 
  for(int k=0;k<P;k++){int i=foc>=0&&U(g)<.6?foc:g()%c.K,j=g()%c.K; D l=U(g)<.3?5:-log(U(g)+1e-12)*L; c.p.push_back({i,j,l});} return c;}
static void show(const Sch&c);
static void show(const Sch&c){printf("   K=%d beta=%g m=",c.K,c.beta);for(D x:c.m)printf("%.4f ",x);printf("\n   plays:");for(auto&p:c.p)printf(" (%d,%d,%.4f)",p.i,p.j,p.len);puts("");}
int main(int ac,char**av){ string md=av[1]; int seed=ac>2?atoi(av[2]):1; D secs=ac>3?atof(av[3]):60; R g(seed); auto t0=chrono::steady_clock::now(); auto el=[&](){return chrono::duration<D>(chrono::steady_clock::now()-t0).count();};
  if(md=="test"){ // W_ab of never played pairs = exp(-beta K_ab); step-size convergence
    D worst=0,wc=0; for(int q=0;q<300;q++){Sch c=rnd(g);Res r=run(c,2e-3,true),r2=run(c,1e-3,true); set<pair<int,int>>pl;for(auto&p:c.p){pl.insert({p.i,p.j});pl.insert({p.j,p.i});}
      for(int a=0;a<c.K;a++)for(int b=0;b<c.K;b++){if(!pl.count({a,b})){D k=0;for(int z=0;z<c.K;z++)k+=c.m[z]*r.d[a][z]*r.d[z][b];worst=max(worst,fabs(r.W[a][b]-exp(-c.beta*k)));}wc=max(wc,fabs(r.W[a][b]-r2.W[a][b]));}}
    printf("max |W-exp(-beta K)| on never played pairs %.2e ; max |W(h)-W(h/2)| %.2e\n",worst,wc); return 0;}
  if(md=="random"){ long n=0; D br=1e9,bt=1e9,bS=0,mv=1e9; Sch cr,ct,cS; while(el()<secs){Sch c=rnd(g);Res r=run(c,4e-3);n++; if(r.ratio<br){br=r.ratio;cr=c;} if(r.tie<bt){bt=r.tie;ct=c;} if(r.Srel>bS){bS=r.Srel;cS=c;} mv=min(mv,r.minv);}
    printf("random seed %d: %ld schedules; min 2int ev/(int e)^2 = %.6f; min (ratio-1)/max(kappa,1e-3) = %.5f; max S/sqrt(2/beta) on open pairs = %.6f; min v = %.2e\n",seed,n,br,bt,bS,mv);
    for(auto*c:{&cr,&ct,&cS}){Res a=run(*c,1e-3);printf("  recheck h=1e-3: ratio %.6f tie %.5f Srel %.6f (x of tie type %.5f)\n",a.ratio,a.tie,a.Srel,a.x);} return 0;}
  // climb: mode 0 minimise (ratio-1)/kappa ; mode 1 maximise S/bound ; mode 2 minimise the ratio subject to x<=0.7 ; beta=2 (mode 1 also other beta)
  int mode=atoi(av[4]); D gb=1e9; Sch gs; long n=0; while(el()<secs){ Sch c=rnd(g); if(mode!=1||U(g)<.5)c.beta=2; if(c.K<2||*min_element(c.m.begin(),c.m.end())<1e-3)continue; if(c.p.size()>25)c.p.resize(25);
    auto obj=[&](const Sch&q,D h){Res r=run(q,h);n++; if(!(r.ratio>=1)||!(r.Srel<=1+1e-9)){static int rep=0;Res z=run(q,h/20);if(!isfinite(r.ratio)||rep++<5)printf("  event at h=%g: ratio %.6g Srel %.6g ; at h/20: ratio %.6g Srel %.6g\n",h,r.ratio,r.Srel,z.ratio,z.Srel); if(!(z.ratio>=1)||!(z.Srel<=1+1e-9)){puts("  *** PERSISTENT EVENT");show(q);} r=z;} if(mode==0)return r.tie; if(mode==1)return -r.Srel; D w=1e9; Res z=run(q,h,true); for(auto&v:z.rec)if(v.size()){vector<pair<D,D>> u;D x=0;for(auto&e:v){if(x+e.first>.7)break;x+=e.first;u.push_back(e);} D a,b;if(u.size()){dstar(u,a,b);w=min(w,a);}} return w;};
    D f=obj(c,1e-2); int fail=0; D sc=.5; while(fail<350&&el()<secs){ Sch q=c; int a=1+g()%2; for(int z=0;z<a;z++){ D u=U(g); int P=q.p.size();
        if(u<.35){auto&p=q.p[g()%P];p.len*=exp(sc*normal_distribution<D>()(g));}
        else if(u<.5){D t=0;q.m[g()%q.K]*=exp(sc*normal_distribution<D>()(g));for(D x:q.m)t+=x;for(D&x:q.m)x/=t;}
        else if(u<.62)q.p.insert(q.p.begin()+g()%(P+1),{int(g()%q.K),int(g()%q.K),U(g)<.3?5:.3*U(g)});
        else if(u<.72&&P>1)q.p.erase(q.p.begin()+g()%P);
        else if(u<.82){swap(q.p[g()%P],q.p[g()%P]);}
        else if(u<.92){auto&p=q.p[g()%P];(U(g)<.5?p.i:p.j)=g()%q.K;}
        else if(q.K<24){ // split a type in two halves of equal mass, copying its plays with half the length
          int k=g()%q.K,n2=q.K++; q.m[k]/=2;q.m.push_back(q.m[k]); vector<Play> np; for(auto p:q.p){if(p.i==k||p.j==k){Play r=p; if(r.i==k)r.i=n2; if(r.j==k)r.j=n2; np.push_back(p);np.push_back(r);}else np.push_back(p);} if(np.size()<120)q.p=np; else {q.K--;q.m.pop_back();q.m[k]*=2;} } }
      if(*min_element(q.m.begin(),q.m.end())<1e-3||q.p.size()>80)continue; D fn=obj(q,1e-2); if(fn<f-1e-9){f=fn;c=q;fail=0;}else{fail++; if(fail%60==0)sc=max(.02,sc*.6);} }
    if(f<gb){gb=f;gs=c;} }
  D f2; {Res r=run(gs,5e-4); printf("climb mode %d seed %d: %ld evaluations, best %.6f ; recheck h=5e-4: ratio %.6f, (ratio-1)/kappa %.6f at x=%.5f, S/bound %.6f, min v %.2e\n",mode,seed,n,gb,r.ratio,(r.ratio-1)/max(r.kap,1e-12),r.x,r.Srel,r.minv); show(gs);} }
