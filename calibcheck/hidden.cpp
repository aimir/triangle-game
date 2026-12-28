// Attack "hidden small set" on step 3b of the plan (single rows tested against type cells only).
// Group model with the pair rule (pairrule/pair.tex, Section 1); then ONE extra vertex x (a copy of a vertex of group g, mass 0) plays only partners k
// from hidden subsets A_c of the groups c: the coarse row of k is that of c, but k is open to all y of a subset B of group Y (possible if H_Yc>0, |B|=H_Yc*m_Y).
// Breaker answers x's plays with claims spread over the whole group c (he does not see A_c). Value: max over time of
//   Shid = |N(x)&O(y)| + |N(y)&O(x)| for y in B   (hidden partners count fully),   Styp = the same with typical partners.
// environment PLAN="masses  a b amount ...": start of the hill climb; NOF=1: the hidden partners k also have N(k) inside C(x), no threats at x (excluded by the repair of atypical pairs); PAS=1: x never got a passive forced claim before; LOAD=1: also partners loaded just before. usage: hidden beta seconds seed groups minmassY [mode]   mode 0 maximise Shid, 1 maximise Styp (control)
#include <bits/stdc++.h>
using namespace std;typedef double d;const int M=8;
d be;int K;mt19937_64 rng;d U(){return uniform_real_distribution<d>(0,1)(rng);}
struct Plan{d m[M];vector<array<d,3>>s;};
struct St{d D[M][M],H[M][M],N[M][M];}; // N[g]: row of a vertex of group g that never gets a passive forced claim (attack a), same plays
d Sab(const St&s,const d*m,int a,int b){d r=0;for(int k=0;k<K;k++)r+=m[k]*(s.D[a][k]*s.H[b][k]+s.D[b][k]*s.H[a][k]);return r;}
bool lost;bool NOF=getenv("NOF")!=nullptr;bool PAS=getenv("PAS")!=nullptr;d SMIN=getenv("SMIN")?atof(getenv("SMIN")):0;
void play(St&s,const d*m,int a,int b,d amt,d step){
  d mx=max(m[a],m[b]);d done=0;
  while(done<amt&&s.H[a][b]>1e-9){d S=Sab(s,m,a,b);if(S>=1){lost=true;return;}
    d dD=min(step/mx,amt-done);d fr=be*(1-min(1.,S+step*.0));dD=min(dD,max(s.H[a][b]/fr,1e-12));
    auto shadow=[&](int x,int c){d Sx=0;for(int k=0;k<K;k++)Sx+=m[k]*(s.D[x][k]*s.H[c][k]+s.D[c][k]*s.N[x][k]);
      for(int k=0;k<K;k++)s.N[x][k]*=exp(-be*m[c]*s.D[c][k]*dD);s.N[x][c]=max(0.,s.N[x][c]-be*max(0.,1-Sx)*dD);};
    shadow(a,b);if(a!=b)shadow(b,a);
    d da[M],db[M];for(int k=0;k<K;k++)da[k]=s.D[a][k],db[k]=s.D[b][k];
    if(a!=b){for(int k=0;k<K;k++){d f=exp(-be*m[a]*da[k]*dD);s.H[k][b]*=f;if(k!=b)s.H[b][k]=s.H[k][b];else s.H[b][b]*=f;}
      for(int k=0;k<K;k++){d f=exp(-be*m[b]*db[k]*dD);s.H[k][a]*=f;if(k!=a)s.H[a][k]=s.H[k][a];else s.H[a][a]*=f;}}
    else for(int k=0;k<K;k++){d f=exp(-be*m[a]*da[k]*dD);s.H[k][a]*=f;if(k!=a)s.H[a][k]=s.H[k][a];else s.H[a][a]*=f;}
    s.D[a][b]+=dD;if(a!=b)s.D[b][a]=s.D[a][b];s.H[a][b]=max(0.,s.H[a][b]-fr*dD);s.H[b][a]=s.H[a][b];done+=dD;}
}
struct Res{d v,typ;int g,y,c1,c2;d b1,b2,Dy,HyC;};
// x phase
void xphase(const St&s,const d*m,int g,int y,int c1,int c2,d dx,Res&R,int mode,d frac){
  d Hx[M],hid[M]={0};for(int k=0;k<K;k++)Hx[k]=PAS?s.N[g][k]:s.H[g][k];d base=0;for(int k=0;k<K;k++)base+=m[k]*s.D[g][k]*s.H[y][k];
  d b[2]={0,0};
  for(int ph=0;ph<2;ph++){int c=ph?c2:c1;if(c<0||s.H[y][c]<=1e-6)return;
    while(Hx[c]>1e-9&&(ph||b[0]<frac)){
      d t1=0,t2=0;for(int k=0;k<K;k++){t1+=m[k]*s.D[g][k]*s.H[c][k]+hid[k]*s.H[c][k];t2+=m[k]*s.D[c][k]*Hx[k];}
      if(NOF)t2=0;d S=t1+t2;if(S>=1)break; // that pair would itself be a win; not counted
      d st=min(dx,max(1e-9,Hx[c]*m[c]/(be*(1-S))));S+=st*(s.H[c][c]-0)*.5;if(S>1)S=1;if(!NOF)for(int k=0;k<K;k++)Hx[k]*=exp(-be*s.D[c][k]*st);
      Hx[c]=max(0.,Hx[c]-be*(1-S)*st/m[c]);hid[c]+=st;b[ph]+=st;
      if(Hx[y]<=1e-9)return;
      d sy=0,th=0,tt=0;for(int k=0;k<K;k++){sy+=m[k]*s.D[y][k]*Hx[k];th+=hid[k];tt+=hid[k]*s.H[y][k];}
      d vh=base+th+sy,vt=base+tt+sy;if(sy<SMIN)continue;d v=mode==1?vt:(mode==2?vh-vt:vh);
      if(v>R.v){R={v,mode==1?vh:vt,g,y,c1,c2,b[0],b[1],0,s.H[y][c]};}
    }
    if(b[0]==0)return;}
}
// attack "fast loaded partners": every partner k (row of group c) first gets a star of level a in cell Q (claims at k follow correctly), then x plays it at once;
// Breaker still answers at x in the whole cell c (stale label of k).
void loaded(const St&s,const d*m,int g,int y,int c,int Q,d a,d dx,Res&R,int mode){
  d Dk[M],Hk[M];for(int k=0;k<K;k++)Dk[k]=s.D[c][k],Hk[k]=s.H[c][k];d l=0;
  while(l<a&&Hk[Q]>1e-9){d S=0;for(int k=0;k<K;k++)S+=m[k]*(Dk[k]*s.H[Q][k]+s.D[Q][k]*Hk[k]);if(S>=1)break;d st=min(dx,Hk[Q]*m[Q]/(be*(1-S)));
    for(int k=0;k<K;k++)Hk[k]*=exp(-be*s.D[Q][k]*st);Hk[Q]=max(0.,Hk[Q]-be*(1-S)*st/m[Q]);Dk[Q]+=st/m[Q];l+=st;}
  if(l<a*.5||Hk[y]<=1e-6)return;
  d Hx[M];for(int k=0;k<K;k++)Hx[k]=PAS?s.N[g][k]:s.H[g][k];d base=0,b=0,o0=0;for(int k=0;k<K;k++)base+=m[k]*s.D[g][k]*s.H[y][k],o0+=m[k]*s.D[g][k]*Hk[k];
  while(Hx[c]>1e-9){d S=o0+b*s.H[c][c];for(int k=0;k<K;k++)S+=m[k]*Dk[k]*Hx[k];if(S>=1)break;
    d st=min(dx,max(1e-9,Hx[c]*m[c]/(be*(1-S))));for(int k=0;k<K;k++)Hx[k]*=exp(-be*Dk[k]*st);Hx[c]=max(0.,Hx[c]-be*(1-S)*st/m[c]);b+=st;
    if(Hx[y]<=1e-9)return;d sy=0;for(int k=0;k<K;k++)sy+=m[k]*s.D[y][k]*Hx[k];if(sy<SMIN)continue;d v=base+b+sy;
    if(mode!=1&&mode!=2&&v>R.v)R={v,base+b*s.H[c][y]+sy,g,y,c,-10-Q,b,l,0,s.H[y][c]};}
}
bool LOAD=getenv("LOAD")!=nullptr;
Res eval(const Plan&p,d step,d minY,int mode){St s;for(int i=0;i<K;i++)for(int j=0;j<K;j++)s.D[i][j]=0,s.H[i][j]=s.N[i][j]=1;lost=false;Res R{0,0,-1,-1,-1,-1,0,0,0,0};
  for(auto&q:p.s){play(s,p.m,(int)q[0],(int)q[1],q[2]/max(p.m[(int)q[0]],p.m[(int)q[1]]),step);if(lost){R.v=-1;return R;}}
  for(int g=0;g<K;g++)for(int y=0;y<K;y++)if(p.m[y]>=minY&&(PAS?s.N[g][y]:s.H[g][y])>1e-6)for(int c1=0;c1<K;c1++)if(p.m[c1]>=minY)for(int c2=-1;c2<K;c2++)if(c2!=c1&&(c2<0||p.m[c2]>=minY)){
    if(c2<0)xphase(s,p.m,g,y,c1,-1,step*.4,R,mode,9);else for(d f:{.1,.3})xphase(s,p.m,g,y,c1,c2,step*.5,R,mode,f);}
  if(PAS)for(int g=0;g<K;g++)for(int y=0;y<K;y++)if(p.m[y]>=minY&&s.N[g][y]>1e-6){d v=0,t=0,sy=0;for(int k=0;k<K;k++){v+=p.m[k]*s.D[g][k]*s.H[y][k];sy+=p.m[k]*s.D[y][k]*s.N[g][k];t+=p.m[k]*(s.D[g][k]*s.H[y][k]+s.D[y][k]*s.H[g][k]);}
    d val=mode==2?v+sy-t:v+sy;if(sy>=SMIN&&val>R.v)R={val,t,g,y,-1,-1,0,0,0,0};}
  if(LOAD)for(int g=0;g<K;g++)for(int y=0;y<K;y++)if(p.m[y]>=minY&&(PAS?s.N[g][y]:s.H[g][y])>1e-6)for(int c=0;c<K;c++)if(p.m[c]>=minY&&s.H[y][c]>1e-6)for(int Q=0;Q<K;Q++)if(p.m[Q]>=minY)for(d a:{.2,.5,.8})loaded(s,p.m,g,y,c,Q,a,step*.4,R,mode);
  return R;}
int main(int ac,char**av){be=atof(av[1]);d sec=atof(av[2]);rng.seed(atoi(av[3]));K=atoi(av[4]);d minY=atof(av[5]);int mode=ac>6?atoi(av[6]):0;
  auto rnd=[&](){Plan p;d t=0;for(int i=0;i<K;i++)t+=p.m[i]=exp(-3*U());for(int i=0;i<K;i++)p.m[i]/=t;int L=1+rng()%8;for(int i=0;i<L;i++)p.s.push_back({(d)(rng()%K),(d)(rng()%K),U()*.8});return p;};
  auto mut=[&](Plan p){int r=rng()%7;if(r==0){int i=rng()%K;p.m[i]*=exp(U()*1.4-.7);d t=0;for(int k=0;k<K;k++)t+=p.m[k];for(int k=0;k<K;k++)p.m[k]/=t;}
    else if(r==1&&p.s.size()<16)p.s.insert(p.s.begin()+rng()%(p.s.size()+1),{(d)(rng()%K),(d)(rng()%K),U()*.5});
    else if(r==2&&p.s.size()>1)p.s.erase(p.s.begin()+rng()%p.s.size());
    else if(r==3){int i=rng()%p.s.size();p.s[i][rng()%2]=rng()%K;}
    else if(r==4&&p.s.size()>1)swap(p.s[rng()%p.s.size()],p.s[rng()%p.s.size()]);
    else {int i=rng()%p.s.size();p.s[i][2]=max(.001,p.s[i][2]*exp(U()*1.-.5));}return p;};
  auto t0=chrono::steady_clock::now();auto el=[&](){return chrono::duration<d>(chrono::steady_clock::now()-t0).count();};
  d gb=-1;Plan G;long ev=0;
  Plan sd;bool hs=getenv("PLAN")!=nullptr;if(hs){stringstream z(getenv("PLAN"));for(int i=0;i<K;i++)z>>sd.m[i];d a,b,c;while(z>>a>>b>>c)sd.s.push_back({a,b,c});Res r=eval(sd,.005,minY,mode);printf("start plan: value %.4f (other %.4f) lost %d x~%d y %d cells %d,%d b %.3f,%.3f\n",r.v,r.typ,(int)lost,r.g,r.y,r.c1,r.c2,r.b1,r.b2);}
  while(el()<sec){Plan c=hs?sd:rnd();d v=eval(c,.02,minY,mode).v;int fail=0;while(fail<250&&el()<sec){Plan e=mut(c);d w=eval(e,.02,minY,mode).v;ev++;if(w>v){v=w,c=e;fail=0;}else{if(w>v-.002&&U()<.2){c=e;v=w;}fail++;}}
    if(v>gb){gb=v;G=c;}}
  printf("beta %.4f groups %d minmass %.3f mode %d evals %ld star value %.4f\n",be,K,minY,mode,ev,1-sqrt(1-2/be));
  for(d st:{.02,.005,.001}){Res r=eval(G,st,minY,mode);printf(" step %.3f: value %.4f (other version %.4f) x~%d y in %d cells %d,%d b %.3f,%.3f\n",st,r.v,r.typ,r.g,r.y,r.c1,r.c2,r.b1,r.b2);}
  printf(" masses");for(int i=0;i<K;i++)printf(" %.4f",G.m[i]);printf("\n plays");for(auto&q:G.s)printf(" %d-%d:%.3f",(int)q[0],(int)q[1],q[2]);puts("");}
