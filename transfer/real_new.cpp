// Copy of ../checks/sim2/sim2.cpp (Theorem 2 strategy) with local Breakers (br=T|U|N|G|E) and Makers relabel, decoy, nested. See NOTES.md.
// usage: sim2 key=value ...   (see P(...) calls in main). Helpers adapted from ../c4_game.cpp.
#include <bits/stdc++.h>
#include <sys/mman.h>
using namespace std;typedef double db;typedef int16_t i16;mt19937_64 R;
map<string,string>ARG;db P(const char*k,db d){auto it=ARG.find(k);return it==ARG.end()?d:atof(it->second.c_str());}
// ---------- certificate functions
const int K0=24;db rhoN[K0+1],eN[K0+1],IG[K0+1],IR[K0+1];const db HH=33/800.0,XX=0.99,B0=40000000.0/18725949.0;
void loadcert(const char*f){ifstream in(f);int i;db a,b;while(in>>i>>a>>b){rhoN[i]=a;eN[i]=b;}IG[0]=IR[0]=0;for(int j=1;j<=K0;j++){IG[j]=IG[j-1]+HH*((eN[j]-j*HH)+(eN[j-1]-(j-1)*HH))/2;IR[j]=IR[j-1]+HH*(rhoN[j]+rhoN[j-1])/2;}}
void cell(db a,int&i,db&t){i=min(K0-1,(int)(a/HH));t=a-i*HH;}
db rhof(db a){int i;db t;cell(a,i,t);return rhoN[i]+(rhoN[i+1]-rhoN[i])*t/HH;}
db Wf(db a){if(a>=XX)return 0;int i;db t;cell(a,i,t);db g0=eN[i]-i*HH,g1=eN[i+1]-(i+1)*HH;return 1-B0*(IG[i]+g0*t+(g1-g0)*t*t/(2*HH));}
db Nf(db a){if(a>XX)a=XX;int i;db t;cell(a,i,t);return exp(-B0*(IR[i]+rhoN[i]*t+(rhoN[i+1]-rhoN[i])*t*t/(2*HH)));}
db rfun(db a){return a>=XX?0:max(0.0,rhof(a)*Wf(a));}
// ---------- state
int n,q;db lam,epsf;bool hedge;
template<class T>T*big(size_t c){size_t b=c*sizeof(T);void*p=mmap(0,b,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);madvise(p,b,MADV_HUGEPAGE);return (T*)p;}
uint8_t*st;i16*A,*posi,*UU;vector<int>du,b,d;vector<vector<int>>N;vector<db>D,nu,M;long E;
inline uint8_t&S(int a,int c){return st[(size_t)a*n+c];}
inline i16&Af(int a,int c){return A[(size_t)a*n+c];}           // |N(a) cap U_c|
inline int Th(int a,int c){return Af(a,c)+Af(c,a);}
inline i16*Up(int u){return UU+(size_t)u*n;}
void rmU(int a,int c){i16*u=Up(a),*p=posi+(size_t)a*n;int i=p[c],l=u[--du[a]];u[i]=l;p[l]=i;}
vector<int>ord,at;
void bubble(int v){int i=at[v];if(!du[v]){for(size_t k=i;k+1<ord.size();k++){ord[k]=ord[k+1];at[ord[k]]=k;}ord.pop_back();at[v]=-1;return;}
 while(i+1<(int)ord.size()&&D[ord[i+1]]>D[v]){ord[i]=ord[i+1];at[ord[i]]=i;i++;}while(i>0&&D[ord[i-1]]<D[v]){ord[i]=ord[i-1];at[ord[i]]=i;i--;}ord[i]=v;at[v]=i;}
void gone(int x,int y){for(int u:N[x])Af(u,y)--;for(int u:N[y])Af(u,x)--;rmU(x,y);rmU(y,x);E--;}
void breaker(int x,int y){S(x,y)=S(y,x)=2;gone(x,y);b[x]++;b[y]++;D[x]-=1;if(at[x]>=0)bubble(x);D[y]-=1;if(at[y]>=0)bubble(y);}
void maker(int x,int y,db dx,db dy){S(x,y)=S(y,x)=1;gone(x,y);i16*u=Up(y);for(int i=0;i<du[y];i++)Af(x,u[i])++;u=Up(x);for(int i=0;i<du[x];i++)Af(y,u[i])++;
 N[x].push_back(y);N[y].push_back(x);d[x]++;d[y]++;D[x]+=dx;bubble(x);D[y]+=dy;bubble(y);}
// first unclaimed partner of v in potential order; within one greedy phase D only decreases, each claim moves at most two vertices down, so everything before hint-2*(claims since) is still claimed
vector<int>hpos,hcl;vector<long>htn;long gturn=0;int gcl=0;
bool greedy(int&bx,int&by){bx=by=-1;db val=-1;if(ord.empty())return false;db top=D[ord[0]];int m=ord.size();
 for(int i=0;i<m;i++){int v=ord[i];db pi=exp(lam*(D[v]-top));if(pi+(i+1<m?exp(lam*(D[ord[i+1]]-top)):0)<=val)break;uint8_t*r=&st[(size_t)v*n];
  int j=htn[v]==gturn?max(0,hpos[v]-2*(gcl-hcl[v])):0;while(j<m&&r[ord[j]])j++;hpos[v]=j;hcl[v]=gcl;htn[v]=gturn;
  if(j<m){db s=pi+exp(lam*(D[ord[j]]-top));if(s>val){val=s;bx=v;by=ord[j];}}}
 if(bx<0)return false;breaker(bx,by);gcl++;return true;}
vector<db>rv; // cached r(M_v)
int hh(int u,int v){return hedge?(int)ceil(rv[u]*nu[v]*q-1e-9):0;}   // h_{u|v}
int Qf(int u,int v){return Th(u,v)+hh(u,v)+hh(v,u);}
vector<int>ub;
int rowmax(int u,int&a){int m=-1;a=-1;i16*p=Up(u),*r=A+(size_t)u*n;for(int i=0;i<du[u];i++){if(i+12<du[u])__builtin_prefetch(&Af(p[i+12],u));int t=r[p[i]]+Af(p[i],u);if(t>m){m=t;a=p[i];}}return m;}
int argmaxth(int&x,int&y){while(1){int u=max_element(ub.begin(),ub.end())-ub.begin();if(ub[u]<0)return -1;int a,m=rowmax(u,a);if(m==ub[u]){x=u;y=a;return m;}ub[u]=m;}}
void check(){for(int u=0;u<n;u++){int c=0;for(int w=0;w<n;w++)c+=!S(u,w);if(c!=du[u]){printf("BUG du\n");exit(1);}for(int v=0;v<n;v++)if(v!=u){int c=0;for(int w:N[u])c+=!S(w,v);if(c!=Af(u,v)&&!(S(u,v)==9)){printf("BUG A %d %d %d %d st %d\n",u,v,c,Af(u,v),S(u,v));exit(1);}}}
 for(size_t i=0;i+1<ord.size();i++)if(D[ord[i]]<D[ord[i+1]]-1e-9){printf("BUG ord\n");exit(1);}}
struct Hist{vector<long>h=vector<long>(400,0);long c=0;db s=0,mx=-9;void add(db e){c++;s+=e;mx=max(mx,e);int k=(int)floor((e+1)*200);h[max(0,min(399,k))]++;}db qt(db p){long t=(long)(p*c),a=0;for(int i=0;i<400;i++){a+=h[i];if(a>t)return (i+1)/200.0-1;}return 9;}};
int main(int argc,char**v){for(int i=1;i<argc;i++){string s=v[i];auto p=s.find('=');ARG[s.substr(0,p)]=s.substr(p+1);}
 loadcert(ARG.count("cert")?ARG["cert"].c_str():"/home/user/triangle-game/cert/cert.txt");
 n=P("n",1000);db beta=P("beta",2.3);q=ceil(sqrt(beta*n)-1e-9);db lq=P("lq",1);lam=lq/q;epsf=P("eps",0);hedge=P("hedge",1);int ell=P("ell",1);db rt=P("rt",0.92);string mk=ARG.count("mk")?ARG["mk"]:"star";R.seed((long)P("seed",1));
 db ms=P("sec",50);long tmax=P("tmax",1e9);bool dbg=P("dbg",0);int bigon=P("big",1);auto t0=chrono::steady_clock::now();
 size_t nn=(size_t)n*n;st=big<uint8_t>(nn);A=big<i16>(nn);posi=big<i16>(nn);UU=big<i16>(nn);du.assign(n,0);b=d=du;N.resize(n);D.assign(n,0);nu.assign(n,1);M=D;ub.assign(n,0);rv.assign(n,rfun(0));hpos=hcl=ub;htn.assign(n,-1);at.assign(n,0);E=(long)n*(n-1)/2;
 for(int i=0;i<n;i++){S(i,i)=3;i16*u=Up(i);for(int j=0;j<n;j++)if(j!=i){posi[(size_t)i*n+j]=du[i];u[du[i]++]=j;}at[i]=i;ord.push_back(i);}
 vector<deque<int>>risk(n);vector<bool>isr(nn,false);deque<int>bigq;vector<char>isbig(n,0);int nbig=0;long nrisk=0;size_t maxq=0;
 // statistics
 int maxth=0,maxQ=0,th2=0,maxd=0;db thx=0,thy=0,t2x=0,t2y=0,Qx=0,Qy=0,maxM=0,maxDb=-9;long turns=0,overQ=0,over3=0,rowsQ=0;bool lost=false;long lostturn=-1;int lostth=0;db lx=0,ly=0;
 db exU=-9,exUx=0,exN=-9,exNx=0;vector<db>bU(11,-9),bN(11,-9),sU(11,0);vector<long>cU(11,0);Hist H1,H2,H3,H4;db fr1=0,fmin1=9;long fn1=0;db wb2=-9,wb5=-9;int Q2=0;db Q2b=0;long turnsQ=0;db cntmax[3]={0,0,0},cntsum[3]={0,0,0};long cntc=0;
 int wx=-1,wy=-1,thT=0,alT=0;db thTx=0,thTy=0;vector<char>role(n,0);
 // ---------- local Breakers: br=T theorem 2; U half at each end, uniform over the open vertices of the level class of the partner; N level class + need-weighted; V level class, needier end, uniform partner;
 // G need-weighted without classes; H like N but the class needs equal levels (up to del) at all earlier snapshots too, taken every snap*nq/2 turns; E like N but with the true types announced by Maker (lab)
 string br=ARG.count("br")?ARG["br"]:"T";db del=P("del",.05)*q,temp=P("temp",1)*q;vector<int>lab(n,0);
 vector<vector<int>>snaps;long snapev=(long)(P("snap",.05)*n*q/2);
 auto cellof=[&](db v){return (int)floor(v/P("cell",del)+.5);}; // C: like H, but the class is a partition into cells of width cell (half cell around 0 first)
 auto locals=[&](int x,int y,int dx,int dy,int k){ if((br=="H"||br=="C")&&(long)snaps.size()<turns/snapev)snaps.push_back(vector<int>(d.begin(),d.end())); // k free claims after the play xy; dx,dy degrees before the move
  // inclass: only partners in the class of the other end; claims that find no such partner go back to the other end, and only then anywhere
  auto put=[&](int z,int other,int dother,int c,bool inclass)->int{if(c<=0||!du[z])return 0;static vector<pair<db,int>>C;C.clear();i16*p=Up(z);
    for(int i=0;i<du[z];i++){int w=p[i];bool in=br=="G"?true:br=="E"?lab[w]==lab[other]:br=="C"?(cellof(d[w])==cellof(dother)&&[&]{for(auto&sn:snaps)if(cellof(sn[w])!=cellof(sn[other]))return false;return true;}()):br=="H"?(fabs((db)d[w]-dother)<=del&&[&]{for(auto&sn:snaps)if(abs(sn[w]-sn[other])>del)return false;return true;}()):fabs((db)d[w]-dother)<=del;if(inclass&&!in)continue;db g=-log(-log(((R()>>11)+.5)*0x1p-53));C.push_back({(br=="U"||br=="V"?0:D[w]/temp)+g,w});}
    c=min(c,(int)C.size());partial_sort(C.begin(),C.begin()+c,C.end(),greater<pair<db,int>>());for(int i=0;i<c;i++)breaker(z,C[i].second);return c;};
  db sp=br=="U"?.5:1/(1+exp(-(D[x]-D[y])/temp));int kx=(int)floor(k*sp+(R()%1000)/1000.);kx=min(kx,k);k-=put(x,y,dy,kx,true);k-=put(y,x,dx,k,true);k-=put(x,y,dy,k,true);
  int k2=(k+1)/2;k-=put(x,y,dy,k2,false);k-=put(y,x,dx,k,false);k-=put(x,y,dy,k,false);return k;};
 // ---------- Maker helpers
 auto rnd=[&](){return 1e-3*(R()%100);};
 auto pickU=[&](int u,auto score){int bw=-1;db bs=-1e18;i16*p=Up(u);for(int i=0;i<du[u];i++){int w=p[i];db s=score(w)+rnd();if(s>bs){bs=s;bw=w;}}return bw;};
 int centre=-1,tx=-1,ty=-1;
 auto star=[&](int&x,int&y){if(centre<0||!du[centre]){centre=-1;db bs=-1e18;for(int i=0;i<n;i++)if(du[i]){db s=-d[i]*3.0*q-b[i]+rnd();if(s>bs){bs=s;centre=i;}}}
   if(centre<0)return false;x=centre;y=pickU(centre,[&](int w){return -(db)d[w]*q-b[w];});return true;};
 auto pairRaise=[&](int&x,int&y){if(tx<0||S(tx,ty)||turns%8==0){if(argmaxth(tx,ty)<0)return false;}
   if(R()%2)swap(tx,ty);auto sc=[&](int w){return (w==ty||S(ty,w))?-1e9:-(db)b[w]*0.01+(db)(d[w]==0);};int w=pickU(tx,sc);
   if(w<0||w==ty||S(ty,w)){swap(tx,ty);w=pickU(tx,sc);if(w<0||w==ty||S(ty,w)){x=tx;y=ty;return true;}}x=tx;y=w;return true;};
 // pair attack (old mk==7)
 int pu=-1,pv=-1,pph=0,ptries=0,pmt=0;db plv=P("p1",0.6);int ps0=P("p2",8),pmax=P("p3",4);
 auto pairAtt=[&](int&x,int&y){auto med=[&](){return D[ord[ord.size()/2]];};int&u=pu;int&vv=pv;
  for(int g=0;g<6&&x<0;g++){
   if(u<0||!du[u]){u=-1;db bs=-1e18;for(int i=0;i<n;i++)if(du[i]){db s=-(db)d[i]*q+du[i];if(s>bs){bs=s;u=i;}}pph=ptries=pmt=0;vv=-1;if(u<0)break;}
   auto sc=[&](int w){return -(db)d[w]*q-0.1*D[w];};
   if(pph==0){if(d[u]<plv*q-ps0){x=u;y=pickU(u,sc);break;}pph=1;}
   if(pph==1){db mx=-1e18;for(int w:N[u])if(du[w])mx=max(mx,D[w]);if(mx<=med()+1||pmt>n)pph=2;else{pmt++;int a=-1;for(int t=0;t<60;t++){int z=ord[R()%ord.size()];if(z==u||S(u,z)==1)continue;if(a<0||d[z]<d[a])a=z;}
      if(a<0){pph=2;continue;}x=a;y=pickU(a,[&](int w){return (w==u||S(u,w)==1?-1e6:0)-(db)d[w]*q-Th(a,w)*1.0*q;});break;}}
   if(pph==2){if(d[u]<plv*q){x=u;y=pickU(u,sc);break;}pph=3;}
   if(at[u]<(int)(ord.size()*0.97)-(int)d[u]){db bs=-1e18;for(int w:N[u])if(du[w]){int z=pickU(w,[&](int z){return (S(u,z)||z==u?-1e9:0)-(db)d[z]*q;});if(z>=0&&!S(u,z)&&z!=u){db s=d[w]+rnd();if(s>bs){bs=s;x=w;y=z;}}}if(x>=0)break;}
   if(vv>=0&&(!du[vv]||S(u,vv)))vv=-1;
   if(vv<0){if(ptries++>=pmax){u=-1;continue;}db bs=-1e18;for(int i=0;i<du[u];i++){int z=Up(u)[i];if(d[z]>0.1*q)continue;db s=Af(u,z)*10.0-D[z]*0.5-(db)d[z];if(s>bs){bs=s;vv=z;}}if(vv<0){u=-1;continue;}}
   int y1=pickU(vv,[&](int w){return (w==u||S(u,w)?-1e9:0)-(db)d[w]*q-0.2*D[w];});if(y1<0||y1==u||S(u,y1)){vv=-1;continue;}x=vv;y=y1;}};
 // ---------- forced-sequence attack
 struct CS{vector<int>T,B,C;vector<int>goal,grp;int ph=-1,cur=0,round=0,act=-1;long t1=0,steps=0;}c;vector<int>gr(n,-1);
 int cm=P("m",1);db cnb=P("nb",0.5),clo=P("lo",0.5),chi=P("hi",0.65),cmar=P("mar",0.1),ckap=P("kap",0.9),ckf=P("kf",1),cset=P("set",0),c4=P("c4",0),c1=P("c1",1),c2=P("c2",1),c3=P("c3",1),clev=P("lev",0.75);int cs0=P("s0",0),cmu=P("mu",1);int cK=P("K",8),cmatch=P("match",0),crr=P("rr",0);
 long protmoves=0;db svBR=-1,svBB=-1,lvB=-1;int maxround=P("rounds",1e6);vector<long>phT(5,0);db svRR=-1;
 auto forced=[&](int&x,int&y){
  for(int g=0;g<2000&&x<0;g++){
   if(c.ph<0){ // new round
     if(c.round>=maxround)return;
     c.round++;fill(role.begin(),role.end(),0);fill(gr.begin(),gr.end(),-1);c.T.clear();c.B.clear();c.C.clear();c.goal.clear();c.cur=0;c.t1=0;c.act=-1;
     vector<pair<db,int>>o;for(int i=0;i<n;i++)if(du[i]>0)o.push_back({d[i]*(db)q*0.2-du[i]*0.5+R()%q*0.1,i});sort(o.begin(),o.end());int nb=min((int)ceil(cnb*q),(int)o.size()/3);if((int)o.size()<cm+nb+cm)return;
     for(auto&e:o){int z=e.second;if((int)c.T.size()<cm){bool ok=true;for(int t:c.T)ok&=!S(z,t);if(ok){c.T.push_back(z);role[z]=1;}}}if((int)c.T.size()<cm)return;
     vector<pair<db,int>>o2;for(auto&e:o){int z=e.second;if(role[z])continue;int k=0;for(int t:c.T)k+=!S(z,t);o2.push_back({e.first*0.02-k*(db)q/cm,z});}sort(o2.begin(),o2.end());
     for(int i=0;i<nb&&i<(int)o2.size();i++){int z=o2[i].second;c.B.push_back(z);role[z]=2;gr[z]=i%cm;c.goal.push_back(i<max(1.0,ckf*nb)?(int)round((chi-(chi-clo)*(i/max(1.0,ckf*nb-1)))*q):1);}
     c.ph=0;}
   db Tq=ord.empty()?0:D[ord[(size_t)((ord.size()-1)*ckap)]];
   if(dbg&&g==0&&c.ph==0&&turns%20==0){auto qq=[&](db f){return D[ord[(size_t)((ord.size()-1)*f)]];};printf("t%ld ord %zu D: top %.0f 1%% %.0f 10%% %.0f 50%% %.0f 90%% %.0f 98%% %.0f bot %.0f | T: D=%.0f at %d d=%d dU=%d |",turns,ord.size(),qq(0),qq(.01),qq(.1),qq(.5),qq(.9),qq(.98),qq(1),D[c.T[0]],at[c.T[0]],d[c.T[0]],du[c.T[0]]);
     int al=0;for(int w:c.B)al+=du[w]>0;printf(" Balive %d:",al);for(int i=0;i<(int)c.B.size();i++){int w=c.B[i];if(d[w]&&i%5==0){int k=0;for(int e:c.B)k+=!S(w,e);printf(" [d%d U%d D%.0f T%d B%d]",d[w],du[w],D[w],!S(w,c.T[0]),k);}}printf("\n");}
   auto fresh=[&](int w){return -(role[w]?1e7:0)-(db)d[w]*q-b[w];};
   auto sink=[&](int p)->bool{ // one move w-z, w in N(p), z in U_p: Breaker must claim zp, D_p does not grow
       int bw=-1,bz=-1;db bs=-1e18;for(int w:N[p])if(!role[w]&&du[w]){db s=-(db)d[w]*q-0.05*b[w]+rnd();if(s>bs){bs=s;bw=w;}}if(bw<0)return false;
       bz=pickU(bw,[&](int z){return fresh(z)-(S(p,z)?1e6:0);});if(bz<0||role[bz]||S(p,bz)){int tr=0;for(int w:N[p])if(!role[w]&&du[w]&&tr++<8){bz=pickU(w,[&](int z){return fresh(z)-(S(p,z)?1e6:0);});if(bz>=0&&!role[bz]&&!S(p,bz)){bw=w;break;}}}
       if(bz<0||role[bz]||S(p,bz))return false;x=bw;y=bz;protmoves++;return true;};
   // leaves of raised vertices: reuse leaves already joined to 1..mu-1 raised vertices (mu=1: always fresh)
   auto leaf=[&](int p){if(cmu<=1)return pickU(p,fresh);static vector<int>cn;cn.assign(n,0);for(int f:c.B)if(f!=p&&d[f]>0.1*q)for(int w:N[f])cn[w]++;return pickU(p,[&](int w){return cn[w]>0&&cn[w]<cmu&&!role[w]?1e5+cn[w]*(db)q-0.01*b[w]:fresh(w);});};
   if(c.ph==0){ // one active vertex at a time: (i) give every protected vertex a leaf and sink its deficit below the crowd by wasted closures; (ii) raise B one by one, sinking each afterwards
     db lim=Tq-cmar*q;
     if(cmatch&&cm>=2&&c.cur+1<(int)c.B.size()){while(c.cur+1<(int)c.B.size()&&x<0){int a=c.B[c.cur],e=c.B[c.cur+1];c.cur+=2;if(!S(a,e)){x=a;y=e;}}if(x>=0)break;}
     // finish the active vertex first
     if(c.act>=0){int p=c.act;bool raising=role[p]==2&&c.t1>=(long)(c.B.size()+cm);int gi=0;if(raising)gi=-cs0+c.goal[find(c.B.begin(),c.B.end(),p)-c.B.begin()];
       if(du[p]&&raising&&d[p]<gi&&du[p]>(int)(P("stopU",1)*(c.B.size()+cm)+max(0.0,D[p]-lim))){int z=leaf(p);if(z>=0&&!role[z]){x=p;y=z;break;}}
       if(du[p]>(int)(P("stopU",1)*0.7*(c.B.size()+cm))&&D[p]>lim&&sink(p))break;c.act=-1;}
     {int p=-1;db bs=lim+cmar*q*0.5;for(int r=0;r<2;r++)for(int z:(r?c.B:c.T))if(du[z]>(int)(P("stopU",1)*0.7*(c.B.size()+cm))&&!N[z].empty()&&D[z]>bs){bs=D[z];p=z;}if(p>=0&&sink(p))break;}
     if(c.t1<(long)(c.B.size()+cm)){int p=c.t1<cm?c.T[c.t1]:c.B[c.t1-cm];c.t1++;if(du[p]&&N[p].empty()){int z=pickU(p,fresh);if(z>=0&&!role[z]){x=p;y=z;c.act=p;break;}}continue;}
     {int bb=-1;for(size_t i=c.t1-c.B.size()-cm;i<c.B.size();i++){c.t1++;if(du[c.B[i]]){bb=c.B[i];break;}}if(bb>=0){c.act=bb;continue;}}
     // phase 0 finished: diagnostics
     {db s1=0,s2=0,n1=0,n2=0,lv=0,s3=0,n3=0;for(int a:c.B){lv+=d[a];for(int t:c.T){s1+=!S(a,t);n1++;}for(int e:c.B)if(e!=a){s2+=!S(a,e);n2++;}}for(int a:c.T)for(int e:c.T)if(a!=e){s3+=!S(a,e);n3++;}if(svBR<0){svBR=s1/n1;svBB=s2/max(1.0,n2);lvB=lv/c.B.size()/q;svRR=n3?s3/n3:1;}}
     c.ph=(cset>0||cs0>0)?3:1;c.cur=0;c.steps=0;c.act=-1;}
   if(c.ph==3||c.ph==4){db lim=Tq-cmar*q;auto prot=[&](){int p=-1;db bs=lim+cmar*q*0.5;for(int r=0;r<2;r++)for(int z:(r?c.B:c.T))if(du[z]>(int)(P("stopU",1)*0.7*(c.B.size()+cm))&&!N[z].empty()&&D[z]>bs){bs=D[z];p=z;}return p>=0&&sink(p);};
     if(c.ph==3){ // settle: neutral matching moves until the leaves of the raised vertices are at crowd level
       db md=D[ord[ord.size()/2]],mx=-1e18;static vector<char>lf;lf.assign(n,0);for(int f:c.B)if(d[f]>0.15*q)for(int w:N[f])if(du[w]){lf[w]=1;mx=max(mx,D[w]);}
       if(mx<=md+1||c.steps++>cset*n){c.ph=4;c.cur=0;c.steps=0;continue;}if(prot())break;
       int a=-1;for(int t=0;t<60;t++){int z=ord[R()%ord.size()];if(role[z]||lf[z])continue;if(a<0||d[z]<d[a])a=z;}if(a<0){c.ph=4;c.cur=0;continue;}
       int z=pickU(a,[&](int w){return (role[w]||lf[w]?-1e7:0)-(db)d[w]*q-Th(a,w)*1.0*q;});if(z<0||role[z]){c.ph=4;c.cur=0;continue;}x=a;y=z;break;}
     // final pushes: every push at f wastes one Breaker edge at each leaf of f
     if(c.act>=0){int f=c.act;if(du[f]&&d[f]<c.goal[c.cur-1]&&c.steps<cs0&&du[f]>(int)(P("stopU",1)*(c.B.size()+cm)+max(0.0,D[f]-lim))){int z=pickU(f,fresh);if(z>=0&&!role[z]){c.steps++;x=f;y=z;break;}}
       if(du[f]>(int)(P("stopU",1)*0.7*(c.B.size()+cm))&&D[f]>lim&&sink(f))break;c.act=-1;}
     if(prot())break;while(c.cur<(int)c.B.size()&&c.goal[c.cur]<0.15*q)c.cur++;if(cs0>0&&c.cur<(int)c.B.size()){c.act=c.B[c.cur++];c.steps=0;continue;}
     c.ph=1;c.cur=0;c.steps=0;}
   if(c.ph==1){ // force the targets
     vector<int>al;for(int t:c.T)if(du[t]&&d[t]<clev*q)al.push_back(t);if(al.empty()||c.steps>8L*q*cm){c.ph=2;c.steps=0;continue;}c.steps++;
     int u=al[0];if(crr==1){for(int t:al)if(d[t]<d[u])u=t;}else if(crr==2){u=al[R()%al.size()];}
     i16*p=Up(u);vector<pair<int,int>>F;for(int i=0;i<du[u];i++){int w=p[i];if(i+12<du[u])__builtin_prefetch(&Af(p[i+12],u));if(d[w]>=0.15*q||role[w]==1)F.push_back({-Th(u,w),w});}int kk=min(cK,(int)F.size());partial_sort(F.begin(),F.begin()+kk,F.end());
     auto sc=[&](int w){if(role[w]==1)return -1e9;int tw=Th(u,w);db s=c3*tw/(db)q;if(c4>0)s+=c4*min(1.05,(tw+hh(u,w)+hh(w,u))/(db)q);if(role[w]==2&&cm>1&&gr[w]!=(int)(find(c.T.begin(),c.T.end(),u)-c.T.begin()))s-=0.3;if(role[w]==3)s-=1;
        if(cm>1){int k=0;for(int t:c.T)k+=t!=u&&!S(t,w)&&!S(t,u);s+=c1*k/(db)(cm-1);}
        if(c2>0&&kk){db k=0,W=0;for(int i=0;i<kk;i++){int f=F[i].second;db ww=1;W+=ww;if(f!=w)k+=ww*(S(f,w)==0);}s+=c2*k/W;}return s-0.02*d[w]/(db)q*(role[w]!=2)-0.001*b[w]/(db)n+1e-4*rnd();};
     int w=-1;db bs=-1e18;for(int i=0;i<du[u];i++){db s=sc(p[i]);if(s>bs){bs=s;w=p[i];}}
     if(dbg&&w>=0){printf("TOP u d=%d U=%d D=%.0f:",d[u],du[u],D[u]);for(int i=0;i<min(kk,14);i++){int f=F[i].second;printf(" %d+%d(d%d,U%d,h%d)%s",Af(u,f),Af(f,u),d[f],du[f],hh(u,f)+hh(f,u),S(f,w)==0?"":"x");}puts("");}
     if(dbg&&w>=0){int nB=0,f=kk?F[0].second:-1;db lv=0;for(int e:c.B)if(!S(u,e)){nB++;lv+=d[e];}printf("PH1 u d=%d U=%d D=%.0f openB=%d avglv %.0f | best f d=%d U=%d th=%d (%d+%d) | play w d=%d U=%d th=%d (%d+%d) openTo f %d\n",d[u],du[u],D[u],nB,nB?lv/nB:0,f>=0?d[f]:0,f>=0?du[f]:0,f>=0?Th(u,f):0,f>=0?Af(u,f):0,f>=0?Af(f,u):0,d[w],du[w],Th(u,w),Af(u,w),Af(w,u),f>=0?!S(f,w):0);}
     if(w<0||role[w]==1){c.ph=2;c.steps=0;continue;}x=u;y=w;break;}
   if(c.ph==2){ // finish: raise the best pair at a target
     if(c.steps++>P("fin",1)*q){c.ph=-1;continue;}int bu=-1,bv=-1,bt=-1;for(int t:c.T)if(du[t]){int a,m=rowmax(t,a);if(m>bt){bt=m;bu=t;bv=a;}}if(bt<0.3*q){c.ph=-1;continue;}
     auto s2=[&](int o){return [&,o](int w){return (w==o||S(o,w)?-1e9:0)-(db)b[w]/n+0.5*Th(bu,w)/q;};};int w=pickU(bu,s2(bv));if(w>=0&&w!=bv&&!S(bv,w)&&(R()%2||du[bv]<2)){x=bu;y=w;break;}int w2=pickU(bv,s2(bu));if(w2>=0&&w2!=bu&&!S(bu,w2)){x=bv;y=w2;break;}if(w>=0&&w!=bv&&!S(bv,w)){x=bu;y=w;break;}x=bu;y=bv;break;}
  }};
 // ---------- new Makers
 int mI=P("mI",12),mA=P("mA",500),stage=0;db XL=P("X",.6)*q;vector<vector<int>>st4(5);vector<int>nest;db h1=P("h1",2.3)*del;long stt[8]={0};db rec[8]={0};int curs=0;
 auto low=[&](int u,auto okf){int bw=-1;db bs=-1e18;i16*p=Up(u);for(int i=0;i<du[u];i++){int w=p[i];if(!okf(w))continue;db s=-(db)d[w]*q-b[w]*.01+rnd();if(s>bs){bs=s;bw=w;}}return bw;};
 auto bestpair=[&](auto&I,auto&J,int&x,int&y){int bt=-1;for(int a:I)for(int e:J)if(a!=e&&!S(a,e)&&Th(a,e)>bt){bt=Th(a,e);x=a;y=e;}return bt;};
 auto relabel=[&](int&x,int&y){
  if(stage==0){vector<int>o(n);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),R);int i=0;for(int t=1;t<=4;t++){int c=t<=2?mA:mI;while(c--){lab[o[i]]=t;st4[t].push_back(o[i++]);}}for(;i<n;i++)st4[0].push_back(o[i]);stage=1;}
  auto&F=st4[0],&A0=st4[1],&A1=st4[2],&I0=st4[3],&I1=st4[4];auto isF=[&](int w){return lab[w]==0;};auto T2=[&](){int a,e;int t=bestpair(I0,I1,a,e);if(t>q){x=a;y=e;return true;}return false;};
  if(T2())return true;
  // chain=1: levels A1 = 0 < F = .9 del < A0 = 1.8 del, all at once: F is similar to both, A0 and A1 are not similar; no relabelling needed
  if(P("chain",0)&&stage==1){db hF=P("hF",.9)*del,hA=P("hA",1.8)*del;int bu=-1;for(int u:F)if(d[u]<hF&&du[u]&&(bu<0||d[u]<d[bu]))bu=u;
    if(bu>=0){int w=low(bu,[&](int w){return lab[w]==0&&d[w]<hF+1;});if(w>=0){x=bu;y=w;return true;}}
    bu=-1;for(auto*Z:{&A0,&I0})for(int u:*Z)if(d[u]<hA&&du[u]&&(bu<0||d[u]<d[bu]))bu=u;if(bu>=0){int w=low(bu,isF);if(w>=0){x=bu;y=w;return true;}}stage=2;stt[1]=turns;}
  if(stage==1){int bu=-1;for(auto*Z:{&A0,&I0})for(int u:*Z)if(d[u]<h1&&du[u]&&(bu<0||d[u]<d[bu]))bu=u;if(bu>=0){int w=low(bu,isF);if(w>=0){x=bu;y=w;return true;}}stage=2;stt[1]=turns;}
  if(stage==2){int bu=-1,bw=-1;for(int u:I1)if(d[u]<XL&&du[u]){int w=low(u,[&](int w){return lab[w]==2;});if(w>=0&&(bu<0||d[u]<d[bu])){bu=u;bw=w;}}if(bu>=0){x=bu;y=bw;return true;}
    stage=P("chain",0)?4:3;stt[2]=turns;int tot=0;db o0=0,oF=0;for(int u:I1){rec[0]+=d[u]/(db)q/mI;for(int w:A0)o0+=!S(u,w);for(int w:F)oF+=!S(u,w);}rec[1]=o0/mI/mA;rec[2]=oF/mI/F.size();}
  if(stage==3){int bu=-1;for(int u:F)if(d[u]<h1&&du[u]&&(bu<0||d[u]<d[bu]))bu=u;if(bu>=0){int w=low(bu,[&](int w){return lab[w]==0&&d[w]<h1+1;});if(w>=0){x=bu;y=w;return true;}}stage=4;stt[3]=turns;}
  if(stage==4){int bu=-1,bw=-1;for(int u:I0)if(du[u]){int w=low(u,[&](int w){return lab[w]==1;});if(w>=0&&(bu<0||d[u]<d[bu])){bu=u;bw=w;}}if(bu>=0&&d[bu]<P("X0",.95)*q){x=bu;y=bw;return true;}
    stage=5;stt[4]=turns;for(int u:I0)rec[3]+=d[u]/(db)q/mI;int a=-1,e=-1;rec[4]=bestpair(I0,I1,a,e)/(db)q;}
  return false;};
 auto decoy=[&](int&x,int&y){ // Z: decoys, raised first; A: leaves; I: centres, all starred into A
  if(stage==0){vector<int>o(n);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),R);for(int i=0;i<n;i++){lab[o[i]]=i<mI?3:i<mI+mA?1:0;st4[lab[o[i]]].push_back(o[i]);}stage=1;}
  {int a,e;if(bestpair(st4[3],st4[3],a,e)>q){x=a;y=e;return true;}}
  if(stage==1){db lz=P("lz",.36)*q;int bu=-1;for(int u:st4[0])if(d[u]<lz&&du[u]&&(bu<0||d[u]<d[bu]))bu=u;if(bu>=0){int w=low(bu,[&](int w){return lab[w]==0&&d[w]<lz+1;});if(w>=0){x=bu;y=w;return true;}
     for(int u:st4[0])if(d[u]<lz&&du[u]){w=low(u,[&](int w){return lab[w]==0&&d[w]<lz+1;});if(w>=0){x=u;y=w;return true;}}}stage=2;stt[1]=turns;}
  if(stage==2){int bu=-1,bw=-1;for(int u:st4[3])if(du[u]){int w=low(u,[&](int w){return lab[w]==1;});if(w>=0&&(bu<0||d[u]<d[bu])){bu=u;bw=w;}}if(bu>=0){x=bu;y=bw;return true;}stage=3;for(int u:st4[3])rec[3]+=d[u]/(db)q/mI;int a,e;rec[4]=bestpair(st4[3],st4[3],a,e)/(db)q;}
  return false;};
 auto nested=[&](int&x,int&y){ // A_0 > A_1 > ...; every step raises the current set by one class width, partners of least level outside
  db rho=P("rho",.4);if(stage==0){nest.resize(n);iota(nest.begin(),nest.end(),0);shuffle(nest.begin(),nest.end(),R);nest.resize(max(2,(int)(n*P("r0",.15))));for(int v:nest)lab[v]=1;curs=1;stage=1;}
  while(1){db goal=curs*P("step",1.3)*del;int bu=-1;for(int v:nest)if(du[v]&&(d[v]<goal||(int)nest.size()<=2)&&(bu<0||d[v]<d[bu]))bu=v;
   if(bu>=0){int w=low(bu,[&](int w){return lab[w]==0;});if(w<0)w=low(bu,[&](int){return true;});x=bu;y=w;return true;}
   if((int)nest.size()<=2)return false;curs++;sort(nest.begin(),nest.end(),[&](int a,int e){return du[a]>du[e];});size_t c=max<size_t>(2,(size_t)(nest.size()*rho));for(size_t i=c;i<nest.size();i++)lab[nest[i]]=0;nest.resize(c);}};
 long cpstep=max(32,(int)(n*P("cp",0.05)));deque<int>recent;int chk=P("check",0);
 // ---------- game loop
 while(E>0&&turns<tmax){if((turns&63)==0&&chrono::duration<db>(chrono::steady_clock::now()-t0).count()>ms)break;
  int x=-1,y=-1;if(wx>=0&&!S(wx,wy)){x=wx;y=wy;}
  else if(mk=="star")star(x,y);else if(mk=="pair")pairAtt(x,y);else if(mk=="forced"){forced(x,y);phT[max(0,min(4,c.ph))]++;}
  else if(mk=="relabel"){if(!relabel(x,y))break;}else if(mk=="decoy"){if(!decoy(x,y))break;}else if(mk=="nested"){if(!nested(x,y))break;}else if(mk=="argmax")argmaxth(x,y);else if(mk=="raise")pairRaise(x,y);
  else if(mk=="mix"){int a,e;int m=argmaxth(a,e);if(m>=P("p1",0.5)*q&&turns%2){tx=a;ty=e;pairRaise(x,y);}else if(!star(x,y)){x=a;y=e;}}
  if(x<0){if(mk=="forced"&&c.round>=maxround)break;if(argmaxth(x,y)<0)break;}
  if(S(x,y)){printf("BUG illegal move\n");return 1;}
  int axy=Af(x,y),ayx=Af(y,x),th=axy+ayx,hx=hh(x,y),hy=hh(y,x),Q=th+hx+hy;int ce=(int)ceil(6*epsf*q-1e-9);
  static vector<pair<int,int>>thr;thr.clear();for(int w:N[x])if(!S(w,y))thr.push_back({w,y});for(int w:N[y])if(!S(w,x))thr.push_back({w,x});if((int)thr.size()!=th){printf("BUG th %d %zu\n",th,thr.size());return 1;}
  db nx=nu[x],ny=nu[y];maker(x,y,q-axy-hy-ce,q-ayx-hx-ce);M[x]+=ny/q;M[y]+=nx/q;rv[x]=rfun(M[x]);rv[y]=rfun(M[y]);turns++;gturn=turns;gcl=0;maxd=max(maxd,max(d[x],d[y]));
  if(th>q){lost=true;lostturn=turns;lostth=th;lx=(d[x]-1)/(db)q;ly=(d[y]-1)/(db)q;break;}
  overQ+=Q>q;int k=q;long need=Q;
  for(auto&e:thr){breaker(e.first,e.second);k--;}
  auto hed=[&](int z,int h){for(int i=0;i<h&&k>0&&du[z];i++){nu[z]*=1-1.0/du[z];breaker(z,Up(z)[R()%du[z]]);k--;}};hed(x,hx);hed(y,hy);
  if(ell){for(int z:{x,y}){int cnt=0;while(cnt<ell&&!risk[z].empty()){int w=risk[z].front();if(S(z,w)){risk[z].pop_front();continue;}if(k<=0){need+=ell-cnt;break;}risk[z].pop_front();breaker(z,w);k--;cnt++;need++;}}
   if(bigon){while(!bigq.empty()&&!du[bigq.front()])bigq.pop_front();if(!bigq.empty()){int z=bigq.front();for(int i=0;i<ell&&k>0&&du[z];i++){breaker(z,Up(z)[R()%du[z]]);k--;need++;}}}}
  over3+=need>q;if(mk=="forced"&&c.ph==1){fr1+=max(0,k)/(db)q;fn1++;fmin1=min(fmin1,max(0,k)/(db)q);}int gx,gy;if(br=="T"){while(k>0&&greedy(gx,gy))k--;}else{ // clean=eps: first up to eps q claims at each end on open partners with at least thr q threats, most threatened first
   db cl=P("clean",0);if(cl>0)for(int z:{x,y}){int c=min(k,(int)ceil(cl*q));vector<pair<int,int>>C;i16*p=Up(z);for(int i=0;i<du[z];i++){int t=Th(z,p[i]);if(t>=P("thr",.9)*q)C.push_back({-t,p[i]});}sort(C.begin(),C.end());for(int i=0;i<c&&i<(int)C.size();i++){breaker(z,C[i].second);k--;}}
   locals(x,y,d[x]-1,d[y]-1,k);}
  // ---- end of turn: statistics, risky pairs (only pairs at x,y can have increased)
  wx=-1;if(!ord.empty())maxDb=max(maxDb,D[ord[0]]/n);
  for(int z:{x,y}){int bb=-1,al=0;i16*p=Up(z);for(int i=0;i<du[z];i++){int w=p[i];if(i+12<du[z])__builtin_prefetch(&Af(p[i+12],z));int t=Th(z,w);if(t>bb)bb=t;if(t>ub[w])ub[w]=t;
     if(t>maxth){maxth=t;thx=d[z]/(db)q;thy=d[w]/(db)q;}if(t>th2&&d[z]>=0.2*q&&d[w]>=0.2*q){th2=t;t2x=d[z]/(db)q;t2y=d[w]/(db)q;}if(t>q){wx=z;wy=w;}if((role[z]==1||role[w]==1)&&t>thT&&min(d[z],d[w])>=0.25*q){thT=t;thTx=d[z]/(db)q;thTy=d[w]/(db)q;}
     int Qz=t+hh(z,w)+hh(w,z);if(Qz>maxQ){maxQ=Qz;Qx=d[z]/(db)q;Qy=d[w]/(db)q;}
     if(d[z]>=0.25*q&&d[w]>=0.25*q){db bd=nu[w]*M[z]+nu[z]*M[w],e2=t/(db)q-bd;H4.add(e2);if(Qz>Q2){Q2=Qz;Q2b=bd+(hh(z,w)+hh(w,z))/(db)q;}}al+=Qz>=rt*q;if(ell&&Qz>=rt*q&&!isr[(size_t)z*n+w]){isr[(size_t)z*n+w]=isr[(size_t)w*n+z]=true;nrisk++;risk[z].push_back(w);risk[w].push_back(z);maxq=max(maxq,max(risk[z].size(),risk[w].size()));}}
   ub[z]=bb;if(role[z]==1)alT=max(alT,al);
   if(du[z]){db m=M[z];maxM=max(maxM,m);db e=du[z]/(db)n-Wf(m),eb=du[z]/(db)n-max(0.0,1-(1-Wf(min(m,XX)))*q/B0*q/n),f=nu[z]-Nf(m);int kb=min(10,(int)(m*10));bU[kb]=max(bU[kb],e);bN[kb]=max(bN[kb],f);sU[kb]+=e;cU[kb]++;if(e>exU){exU=e;exUx=m;}if(m>=0.2)wb2=max(wb2,eb);if(m>=0.5)wb5=max(wb5,eb);if(f>exN){exN=f;exNx=m;}}}
  recent.push_front(x);if(recent.size()>40)recent.pop_back();
  if(chk&&turns%chk==0)check();
  if(bigon&&ell&&turns%max(16,q/4)==0){db cb=P("cbig",0.12);vector<int>cnt(n,0);for(int u=0;u<n;u++)if(d[u]>=cb*q){i16*r=A+(size_t)u*n;db mu=M[u]*q;for(int w=0;w<n;w++)cnt[w]+=r[w]>nu[w]*mu+cb*q;}for(int w=0;w<n;w++)if(du[w]&&!isbig[w]&&cnt[w]>=P("dbig",0.02)*n){isbig[w]=1;nbig++;bigq.push_back(w);}}
  if(turns%cpstep==0){vector<int>us;for(int u=0;u<n;u++)if(du[u]&&d[u]>=0.3*q)us.push_back(u);shuffle(us.begin(),us.end(),R);if(us.size()>30)us.resize(30);for(int u:recent)if(du[u]&&d[u]>=0.3*q&&find(us.begin(),us.end(),u)==us.end())us.push_back(u);
   for(int u:us){int k3[3]={0,0,0};for(int i=0;i<du[u];i++){int w=Up(u)[i];db e=Af(u,w)/(db)q-nu[w]*M[u];H1.add(e);if(nu[w]<0.9)H2.add(e);if(nu[w]<0.75)H3.add(e);for(int j=0;j<3;j++)k3[j]+=e>0.05*(j+1);}for(int j=0;j<3;j++){cntmax[j]=max(cntmax[j],(db)k3[j]);cntsum[j]+=k3[j];}cntc++;}}
 }
 db el=chrono::duration<db>(chrono::steady_clock::now()-t0).count();
 if(P("short",0)){printf("n=%d q=%d beta=%.3f br=%s mk=%s seed=%d %s turns=%ld maxS/q=%.3f(levels %.2f,%.2f) maxQ/q=%.3f",n,q,(db)q*q/n,br.c_str(),mk.c_str(),(int)P("seed",1),lost?"MAKER_WINS":"ok",turns,maxth/(db)q,thx,thy,maxQ/(db)q);if(lost)printf(" win S=%.3f levels %.2f %.2f",lostth/(db)q,lx,ly);printf(" stage=%d rec: I1 level %.2f, open to A0 %.2f, to F %.2f; I0 level %.2f, best S %.2f; t=%.0f\n",stage,rec[0],rec[1],rec[2],rec[3],rec[4],el);return 0;}
 if(P("obj",0)){printf("%.4f %d %ld %.4f %.4f %d\n",lost?1.0+1.0/turns*n:(mk=="forced"?thT:th2)/(db)q,(int)lost,turns,maxth/(db)q,maxQ/(db)q,alT);return 0;}
 if(!P("csv",0))printf("n=%d q=%d b=%.3f lq=%.1f eps=%.3f hedge=%d ell=%d rt=%.2f mk=%s seed=%d | %s turns=%ld/%.0f%% | maxth/q=%.3f(%.2f,%.2f) two=%.3f(%.2f,%.2f) maxQ/q=%.3f(%.2f,%.2f) | Q>q:%ld s123>q:%ld | dmax=%.3f Mmax=%.3f max(D-b)/n=%.3f | exU=%.3f@%.2f exN=%.3f@%.2f",
  n,q,(db)q*q/n,lq,epsf,(int)hedge,ell,rt,mk.c_str(),(int)P("seed",1),lost?"MAKER_WINS":"breaker_ok",turns,100.0*(1-2.0*E/(n*(n-1.0))),maxth/(db)q,thx,thy,th2/(db)q,t2x,t2y,maxQ/(db)q,Qx,Qy,overQ,over3,maxd/(db)q,maxM,maxDb,exU,exUx,exN,exNx);
 if(!P("csv",0)){
 if(lost)printf(" | win th=%d levels %.2f %.2f",lostth,lx,ly);
 printf(" | risky=%ld maxqueue=%zu big=%d",nrisk,maxq,nbig);
 for(auto*h:{&H1,&H2,&H3})if(h->c)printf(" | e%s: c=%ld mean=%.3f q99=%.3f q999=%.3f max=%.3f",h==&H1?"":h==&H2?"(nu<.9)":"(nu<.75)",h->c,h->s/h->c,h->qt(.99),h->qt(.999),h->mx);
 if(cntc)printf(" | exceed>.05/.10/.15 per u: mean %.1f %.2f %.2f max %.0f %.0f %.0f",cntsum[0]/cntc,cntsum[1]/cntc,cntsum[2]/cntc,cntmax[0],cntmax[1],cntmax[2]);
 if(mk=="forced")printf(" | thT=%.3f(%.2f,%.2f) riskyAtT=%d rounds=%d B-T=%.2f B-B=%.2f T-T=%.2f lvB=%.2f prot=%ld ph=%ld/%ld/%ld/%ld/%ld",thT/(db)q,thTx,thTy,alT,c.round,svBR,svBB,svRR,lvB,protmoves,phT[0],phT[3],phT[4],phT[1],phT[2]);
 printf(" | t=%.1f\n",el);
 }
 if(P("csv",0)){db u2=-9;for(int i=2;i<11;i++)u2=max(u2,bU[i]);
  printf("CSV n=%d b=%.3f %s h%d l%d s%d %s t%.0f%% th=%.3f two=%.3f thT=%.3f Q=%.3f Q2=%.3f(bd %.3f) Q>q:%ld s123>q:%ld alT=%d mq=%zu nr=%ld big=%d U=%+.4f U.2=%+.4f Ub.2=%+.4f Ub.5=%+.4f N=%+.4f D=%.3f e99.9=%.3f emax=%.3f e75=%.3f/%.3f/%.3f cnt=%.0f,%.0f,%.0f pair=%.3f/%.3f/%.3f free1=%.2f/%.2f BT=%.2f BB=%.2f TT=%.2f\n",n,(db)q*q/n,mk.c_str(),(int)hedge,ell,(int)P("seed",1),lost?"MWIN":"ok",100*(1-2.0*E/(n*(n-1.0))),maxth/(db)q,th2/(db)q,thT/(db)q,maxQ/(db)q,Q2/(db)q,Q2b,overQ,over3,alT,maxq,nrisk,nbig,exU,u2,wb2,wb5,exN,maxDb,H1.c?H1.qt(.999):-9,H1.mx,H3.c?H3.s/H3.c:-9,H3.c?H3.qt(.999):-9,H3.mx,cntmax[0],cntmax[1],cntmax[2],H4.c?H4.s/H4.c:-9,H4.c?H4.qt(.999):-9,H4.mx,fn1?fr1/fn1:-1,fmin1,svBR,svBB,svRR);return 0;}
 if(P("prof",0)){printf("  M-bin: max|U|/n-W, mean, max nu-N\n");for(int i=0;i<11;i++)if(cU[i])printf("  %.1f  %+.4f %+.4f %+.4f  (%ld)\n",i/10.0,bU[i],sU[i]/cU[i],bN[i],cU[i]);}
}
