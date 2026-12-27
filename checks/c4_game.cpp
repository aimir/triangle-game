// Check 4: real triangle game. usage: c4_game n beta Xfrac lamq epsf r maker seed [p1 p2 p3] [maxsec]
// Breaker: (1) all threats, (2) h=ceil(kappa q) uniformly random hedges at u then v, (3) optional cleaning: r highest-age risky pairs at u and v
// (r=0 disables; 'big vertex' cleaning is not implemented), (4) greedy max pot(u)+pot(v), pot=exp(lam(f(d)-b)), p_i=(1-kappa-epsf)q-i.
#include <bits/stdc++.h>
using namespace std;typedef double db;mt19937_64 R;
int n,q,h;db X,kap,lam,epsf,beta_;
vector<uint8_t>st;vector<int16_t>T;vector<int>pos,U;vector<int>du;vector<vector<int>>N;vector<int>b,d;vector<db>D;vector<int>f_;long E;
inline uint8_t&S(int a,int c){return st[(size_t)a*n+c];}
inline int16_t&Th(int a,int c){return T[(size_t)a*n+c];}
void pr(int a,int c,int x){Th(a,c)+=x;Th(c,a)+=x;}
void rmU(int a,int c){int*u=&U[(size_t)a*n];int*p=&pos[(size_t)a*n];int i=p[c],l=u[--du[a]];u[i]=l;p[l]=i;}
void gone(int a,int c){rmU(a,c);rmU(c,a);E--; pr(a,c,-15000);}
// th(uv)=|N(u)&U_v|+|N(v)&U_u|
db F(int k){return (1-kap-epsf)*q*k-(db)k*(k-1)/2;}
vector<int>ord,at;
void bubble(int v){int i=at[v];if(!du[v]){for(size_t k=i;k+1<ord.size();k++){ord[k]=ord[k+1];at[ord[k]]=k;}ord.pop_back();at[v]=-1;return;}
 while(i+1<(int)ord.size()&&D[ord[i+1]]>D[v]){ord[i]=ord[i+1];at[ord[i]]=i;i++;}while(i>0&&D[ord[i-1]]<D[v]){ord[i]=ord[i-1];at[ord[i]]=i;i--;}ord[i]=v;at[v]=i;}
void breaker(int x,int y){S(x,y)=S(y,x)=2;for(int u:N[x])pr(u,y,-1);for(int u:N[y])pr(u,x,-1);gone(x,y);b[x]++;b[y]++;D[x]-=1;D[y]-=1;if(at[x]>=0)bubble(x);if(at[y]>=0)bubble(y);}
void maker(int x,int y){for(int u:N[x])pr(u,y,-1);for(int u:N[y])pr(u,x,-1);S(x,y)=S(y,x)=1;gone(x,y);
 for(int i=0;i<du[y];i++){int w=U[(size_t)y*n+i];pr(x,w,1);} for(int i=0;i<du[x];i++){int w=U[(size_t)x*n+i];pr(y,w,1);}
 N[x].push_back(y);N[y].push_back(x);d[x]++;d[y]++;D[x]=F(d[x])-b[x];D[y]=F(d[y])-b[y];bubble(x);bubble(y);}
bool greedy(){int bx=-1,by=-1;db val=-1;if(ord.empty())return false;db top=D[ord[0]];int m=ord.size();
 for(int i=0;i+1<m;i++){db pi=exp(lam*(D[ord[i]]-top));if(pi+exp(lam*(D[ord[i+1]]-top))<=val)break;uint8_t*r=&st[(size_t)ord[i]*n];
  for(int j=i+1;j<m;j++)if(!r[ord[j]]){db s=pi+exp(lam*(D[ord[j]]-top));if(s>val){val=s;bx=ord[i];by=ord[j];}break;}}
 if(bx<0)return false;breaker(bx,by);return true;}
vector<int>ub;int rowmax(int u,int&arg){int m=-1;arg=-1;int*p=&U[(size_t)u*n];int16_t*t=&T[(size_t)u*n];for(int i=0;i<du[u];i++)if(t[p[i]]>m){m=t[p[i]];arg=p[i];}return m;}
int argmaxth(int&x,int&y){while(1){int u=max_element(ub.begin(),ub.end())-ub.begin();if(ub[u]<0)return -1;int a,m=rowmax(u,a);if(m==ub[u]){x=u;y=a;return m;}ub[u]=m;}}
int main(int c,char**v){n=atoi(v[1]);beta_=atof(v[2]);db xf=atof(v[3]);db lq=atof(v[4]);epsf=atof(v[5]);int r=atoi(v[6]);int mk=atoi(v[7]);R.seed(atoi(v[8]));
 db p1=c>9?atof(v[9]):0,p2=c>10?atof(v[10]):0,p3=c>11?atof(v[11]):0,ms=c>12?atof(v[12]):50;auto t0=chrono::steady_clock::now();
 q=ceil(sqrt(beta_*n));db be=(db)q*q/n;db XM=2*sqrt(2.0)-2;X=2/be+xf*(XM-2/be);if(2/be>=XM)X=XM;kap=(1-X)/2;h=ceil(kap*q-1e-9);lam=lq/q;
 st.assign((size_t)n*n,0);T.assign((size_t)n*n,0);pos.assign((size_t)n*n,0);U.assign((size_t)n*n,0);du.assign(n,0);N.resize(n);b.assign(n,0);d.assign(n,0);D.assign(n,0);at.assign(n,0);ub.assign(n,0);E=(long)n*(n-1)/2;
 for(int i=0;i<n;i++){S(i,i)=3;for(int j=0;j<n;j++)if(j!=i){pos[(size_t)i*n+j]=du[i];U[(size_t)i*n+du[i]++]=j;}ord.push_back(i);at[i]=i;}
 vector<deque<int>>risk(r?n:0);db risk_t=getenv("RISK")?atof(getenv("RISK")):0.9;vector<vector<char>>isr(r?n:0,vector<char>(r?n:0,0));
 int A=p1>0?(int)(p1*q):q,Rn=p3>0?(int)(p3*q):2*q;db lev=p2>0?p2:0.6;vector<int>AA,RR,WW;{vector<int>p(n);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),R);for(int i=0;i<n;i++)(i<A?AA:i<A+Rn?RR:WW).push_back(p[i]);}
 vector<char>inR(n,0),inA(n,0);for(int x:RR)inR[x]=1;for(int x:AA)inA[x]=1;
 int centre=-1,phase=0,tx=-1,ty=-1;size_t maxq=0;vector<db>nuv(n,1.0);db exn=-9,exnx=0;int maxth=0,maxd=0,turns=0,over=0,thR=0;db exU=-9,exUx=0;bool lost=false;db thx=0,thy=0;int th2=0;db t2x=0,t2y=0;vector<db>exb(12,-9);long gsum=0;
 while(E>0){ if((turns&255)==0&&chrono::duration<db>(chrono::steady_clock::now()-t0).count()>ms)break;
  int x=-1,y=-1;
  auto pickU=[&](int u,auto score){int bw=-1;db bs=-1e18;for(int i=0;i<du[u];i++){int w=U[(size_t)u*n+i];db s=score(w)+1e-3*(R()%100);if(s>bs){bs=s;bw=w;}}return bw;};
  auto star=[&](bool onlyR){ if(centre<0||!du[centre]){centre=-1;db bs=-1e18;for(int i=0;i<n;i++)if(du[i]&&(!onlyR||inR[i])){db s=-d[i]*3.0*q-b[i]+1e-3*(R()%100);if(s>bs){bs=s;centre=i;}}}
    if(centre<0)return false; int w=pickU(centre,[&](int w){return (onlyR&&!inR[w]?-1e9:0)-(db)b[w]-0.0*d[w];}); if(onlyR&&!inR[w]){centre=-1;for(int i:RR)if(du[i]){bool ok=false;for(int j=0;j<du[i];j++)ok|=inR[U[(size_t)i*n+j]];if(ok&&d[i]<0.3*q){centre=i;break;}}if(centre<0)return false;w=pickU(centre,[&](int w){return (!inR[w]?-1e9:0)-(db)b[w];});if(!inR[w])return false;}
    x=centre;y=w;return true;};
  auto pairRaise=[&](){ // target = current max-th pair; add a common unclaimed neighbour to one side
    if(tx<0||S(tx,ty)||turns%8==0){if(argmaxth(tx,ty)<0)return false;}
    if(R()%2)swap(tx,ty);int w=pickU(tx,[&](int w){return (w==ty||S(ty,w))?-1e9:-(db)b[w]*0.01+ (db)(d[w]==0);});
    if(w<0||w==ty||S(ty,w)){swap(tx,ty);w=pickU(tx,[&](int w){return (w==ty||S(ty,w))?-1e9:-(db)b[w];});if(w<0||w==ty||S(ty,w)){x=tx;y=ty;return true;}}
    x=tx;y=w;return true;};
  if(mk==0){if(!star(false))argmaxth(x,y);}
  else if(mk==1){ // raise A to level lev with partners in W, then stars inside R with leaves in R (chosen in U of the best A partner), then pair raising
    if(phase==0){int u=-1;for(int a:AA)if(du[a]&&d[a]<lev*q&&(u<0||d[a]<d[u]))u=a;if(u>=0){int w=pickU(u,[&](int w){return (inR[w]||inA[w]?-1e9:0)-(db)d[w]*q-b[w];});if(!inR[w]&&!inA[w]){x=u;y=w;}else phase=1;}else phase=1;}
    if(phase==1&&x<0){ if(centre<0||!du[centre]){centre=-1;for(int z:RR)if(du[z]&&d[z]<0.3*q&&(centre<0||b[z]<b[centre]))centre=z;}
      if(centre>=0){int bt=-1;for(int a:AA)if(!S(centre,a)&&(bt<0||Th(centre,a)>Th(centre,bt)))bt=a; int w=pickU(centre,[&](int w){return (!inR[w]?-1e9:0)+(bt>=0&&!S(bt,w)?1e4:0)-(db)b[w];});if(w>=0&&inR[w]){x=centre;y=w;}else{centre=-1;phase=2;}}else phase=2;}
    if(phase==2&&x<0)pairRaise(); }
  else if(mk==2){argmaxth(x,y);}
  else if(mk==3){pairRaise();}
  else if(mk==4){ // level raising of A with ALL leaves in the small set R, then pair raising
    if(phase==0){int u=-1;for(int a:AA)if(du[a]&&d[a]<lev*q&&(u<0||d[a]<d[u]))u=a;if(u>=0){int w=pickU(u,[&](int w){return (!inR[w]?-1e9:0)-(db)b[w];});if(w>=0&&inR[w]){x=u;y=w;}else phase=1;}else phase=1;}
    if(phase&&x<0)pairRaise(); }
  else if(mk==5){ // max threat, but stars until some threat >0.5q appears
    int a,e;int m=argmaxth(a,e);if(m>=0.5*q&&turns%2){tx=a;ty=e;pairRaise();}else if(!star(false)){x=a;y=e;}}
  else if(mk==6){ // targeted pair attack: star u to lev*q; keep D_u low by forcing threat closures at u; star at v with leaves in U_u (N(u) has surplus so greedy avoids it)
    static int u=-1,vv=-1;static int lowrank=p1>0?(int)(p1*q):2*q; static db lv=p2>0?p2:0.586;static int tries=0;
    auto fresh=[&](int avoid){int bv=-1;db bs=-1e18;for(int i=0;i<n;i++)if(du[i]&&i!=avoid&&(avoid<0||!S(avoid,i))){db s=-d[i]*1.0*q-b[i]+(avoid>=0?0.0:0)+1e-3*(R()%100);if(avoid>=0){int c=0;for(int w:N[avoid])c+=!S(i,w);s=c*(1.0+0*p3)-0.6*d[i]*q-0.05*b[i]+1e-3*(R()%100);}if(s>bs){bs=s;bv=i;}}return bv;};
    for(int guard=0;guard<4&&x<0;guard++){
      if(u<0||!du[u]||tries>12){u=fresh(-1);vv=-1;tries=0;if(u<0)break;}
      if(d[u]<lv*q){x=u;y=pickU(u,[&](int w){return -(db)d[w]*q+D[w]*0.1;});break;}
      bool prot=at[u]<(int)ord.size()-lowrank;
      if(prot){db bs=-1e18;for(int w:N[u])if(du[w]){int z=pickU(w,[&](int z){return (S(u,z)||z==u?-1e9:0)-(db)d[z]*q;});if(z>=0&&!S(u,z)&&z!=u){db s=-d[w]*q+1e-3*(R()%100);if(s>bs){bs=s;x=w;y=z;}}}if(x>=0)break;}
      if(getenv("DBG")&&vv>=0&&turns<400){int c1=0,c2=0;for(int w:N[u])c1+=!S(w,vv);for(int w:N[vv])c2+=!S(w,u);int ru=at[u],lowN=0;for(int w:N[u])lowN+=at[w]>=(int)ord.size()-2*q;printf("t%d du=%d Uu=%d dv=%d Uv=%d NuUv=%d NvUu=%d st=%d rank_u=%d lowNu=%d Dtop=%.1f Du=%.1f Dv=%.1f\n",turns,d[u],du[u],d[vv],du[vv],c1,c2,S(u,vv),ru,lowN,D[ord[0]],D[u],D[vv]);}
      if(vv<0||!du[vv]||S(u,vv)){vv=fresh(u);tries++;if(vv<0){u=-1;continue;}}
      int y1=pickU(vv,[&](int w){return (w==u||S(u,w)?-1e9:0)-(db)d[w]*q-0.2*D[w];}); if(y1<0||y1==u||S(u,y1)){u=-1;continue;}
      if(d[vv]>=lv*q&&R()%2){int y2=pickU(u,[&](int w){return (w==vv||S(vv,w)?-1e9:0)-(db)d[w]*q;});if(y2>=0&&y2!=vv&&!S(vv,y2)){x=u;y=y2;break;}}
      x=vv;y=y1;}
    if(x>=0&&vv>=0&&!S(u,vv)&&Th(u,vv)>q){x=u;y=vv;} }
  else if(mk==7){ // refined pair attack: star u to lv*q-s; matching phase levels all deficits; s more star moves make N(u) low-deficit; protect u; star v with leaves in U_u
    static int u=-1,vv=-1,ph=0,tries=0,mt=0;static db lv=p1>0?p1:0.6;static int s0=p2>0?(int)p2:4;static int maxtries=p3>0?(int)p3:4;static vector<char>mine;
    auto med=[&](){return D[ord[ord.size()/2]];};
    auto q90=[&](){return D[ord[min(ord.size()-1,(size_t)(ord.size()*0.8))]];};
    for(int guard=0;guard<6&&x<0;guard++){
      if(u<0||!du[u]){u=-1;db bs=-1e18;for(int i=0;i<n;i++)if(du[i]){db s=-(db)d[i]*q+du[i];if(s>bs){bs=s;u=i;}}ph=0;tries=0;mt=0;vv=-1;if(u<0)break;}
      if(ph==0){if(d[u]<lv*q-s0){x=u;y=pickU(u,[&](int w){return -(db)d[w]*q-0.1*D[w];});break;}ph=1;}
      if(ph==1){db mx=-1e18;for(int w:N[u])if(du[w])mx=max(mx,D[w]);if(mx<=med()+1||mt>n){ph=2;}else{ mt++; // matching move between lowest-degree vertices outside N(u)+u
          int a=-1;for(int t=0;t<60;t++){int z=ord[R()%ord.size()];if(z==u||S(u,z)==1)continue;if(a<0||d[z]<d[a])a=z;}
          if(a<0){ph=2;continue;}int z=pickU(a,[&](int w){return (w==u||S(u,w)==1?-1e6:0)-(db)d[w]*q-Th(a,w)*1.0*q;});x=a;y=z;break;}}
      if(ph==2){if(d[u]<lv*q){x=u;y=pickU(u,[&](int w){return -(db)d[w]*q-0.1*D[w];});break;}ph=3;}
      if(ph==3){ if(at[u]<(int)(ord.size()*0.97)-(int)d[u]){db bs=-1e18;for(int w:N[u])if(du[w]){int z=pickU(w,[&](int z){return (S(u,z)||z==u?-1e9:0)-(db)d[z]*q;});if(z>=0&&!S(u,z)&&z!=u){db s=d[w]*1.0+1e-3*(R()%100);if(s>bs){bs=s;x=w;y=z;}}}if(x>=0)break;}
        if(vv>=0&&(!du[vv]||S(u,vv))){vv=-1;}
        if(vv<0){if(tries++>=maxtries){u=-1;continue;}db bs=-1e18;for(int i=0;i<du[u];i++){int z=U[(size_t)u*n+i];if(d[z]>0.1*q)continue;int c=0;for(int w:N[u])c+=!S(z,w);db s=c*10.0-D[z]*0.5-(db)d[z];if(s>bs){bs=s;vv=z;}}if(vv<0){u=-1;continue;}}
        int y1=pickU(vv,[&](int w){return (w==u||S(u,w)?-1e9:0)-(db)d[w]*q-0.2*D[w];});
        if(y1<0||y1==u||S(u,y1)){vv=-1;continue;} x=vv;y=y1;}}
    if(vv>=0&&u>=0&&!S(u,vv)&&Th(u,vv)>q){x=u;y=vv;} 
    if(getenv("DBG")&&vv>=0&&u>=0){int c1=0,c2=0;for(int w:N[u])c1+=!S(w,vv);for(int w:N[vv])c2+=!S(w,u);printf("t%d du=%d Uu=%d dv=%d Uv=%d NuUv=%d NvUu=%d st=%d rank_u=%d/%zu Dtop=%.1f Dmed=%.1f Du=%.1f Dv=%.1f\n",turns,d[u],du[u],d[vv],du[vv],c1,c2,S(u,vv),at[u],ord.size(),D[ord[0]],med(),D[u],D[vv]);}}
  else if(mk==8){ // overload attack on cleaning: m needy centres u_1..u_m raised to lv*q-s0, matching phase, final pushes, then stars at v with leaves unclaimed to as many u_i as possible
    static vector<int>C;static int ph=0,cur=0,vv=-1,mt=0,tries=0;static db lv=p1>0?p1:0.6;static int s0=p2>0?(int)p2:4,m=p3>0?(int)p3:5;static vector<int>nxt;
    auto med=[&](){return D[ord[ord.size()/2]];};
    for(int guard=0;guard<8&&x<0;guard++){
      if(C.empty()){vector<pair<db,int>>o;for(int i=0;i<n;i++)if(du[i])o.push_back({(db)d[i]*q-du[i]+1e-3*(R()%100),i});sort(o.begin(),o.end());for(int i=0;i<m&&i<(int)o.size();i++)C.push_back(o[i].second);ph=0;cur=0;mt=0;vv=-1;tries=0;if(C.empty())break;}
      auto isC=[&](int w){return find(C.begin(),C.end(),w)!=C.end();};
      if(ph==0||ph==2){db L=ph==0?lv*q-s0:lv*q;while(cur<m&&cur<(int)C.size()&&(!du[C[cur]]||d[C[cur]]>=L))cur++;if(cur<(int)C.size()){x=C[cur];y=pickU(x,[&](int w){return (isC(w)?-1e7:0)-(db)d[w]*q-0.1*D[w];});break;}ph++;cur=0;}
      if(ph==1){db mx=-1e18;for(int u:C)for(int w:N[u])if(du[w])mx=max(mx,D[w]);if(mx<=med()+1||mt>n)ph=2;else{mt++;int a=-1;for(int t=0;t<60;t++){int z=ord[R()%ord.size()];bool bad=false;for(int u:C)bad|=z==u||S(u,z)==1;if(!bad&&(a<0||d[z]<d[a]))a=z;}
          if(a<0){ph=2;continue;}x=a;y=pickU(a,[&](int w){db s=-(db)d[w]*q-Th(a,w)*1.0*q;for(int u:C)if(w==u||S(u,w)==1)s-=1e6;return s;});break;}}
      if(ph==3){ if(vv>=0&&(!du[vv]||d[vv]>=0.75*q))vv=-1; if(vv>=0){int al=0;for(int u:C)al+=!S(u,vv)&&u!=vv;if(!al)vv=-1;}
        if(vv<0){if(tries++>=3){C.clear();continue;}db bs=-1e18;for(int z=0;z<n;z++)if(du[z]&&d[z]<0.1*q&&!isC(z)){int c=0;for(int u:C)if(!S(u,z)){for(int w:N[u])c+=!S(z,w);}db s=c*1.0-D[z]*0.5-d[z];if(s>bs){bs=s;vv=z;}}if(vv<0){C.clear();continue;}}
        {int need=-1;for(int u:C)if(du[u]&&u!=vv&&!S(u,vv)&&at[u]<(int)(ord.size()*0.97)-(int)(m*lv*q)){need=u;break;} // keep every u_i low-deficit
          if(need>=0){db b2=-1e18;for(int w:N[need])if(du[w]){int z=pickU(w,[&](int z){return (S(need,z)||z==need||isC(z)?-1e9:0)-(db)d[z]*q;});if(z>=0&&!S(need,z)&&z!=need&&!isC(z)){db s=d[w]*1.0+1e-3*(R()%100);if(s>b2){b2=s;x=w;y=z;}}}if(x>=0)break;}}
        x=vv;y=pickU(vv,[&](int w){db s=-(db)d[w]*0.3-0.02*D[w];if(isC(w))return -1e9;for(int u:C)if(!S(u,vv)&&u!=vv)s+=(S(u,w)==0)*(1.0+4.0*max<db>(0,Th(u,vv))/q);return s;});}}
    if(vv>=0&&x==vv)for(int u:C)if(u!=vv&&!S(u,vv)&&Th(u,vv)>q){y=u;break;} }
  if(x<0){if(argmaxth(x,y)<0)break;}
  if(d[x]+1>maxd)maxd=d[x]+1;if(d[y]+1>maxd)maxd=d[y]+1;
  int th=Th(x,y);vector<pair<int,int>>thr;for(int w:N[x])if(!S(w,y))thr.push_back({w,y});for(int w:N[y])if(!S(w,x))thr.push_back({w,x});
  if((int)thr.size()!=th){printf("BUG th %d vs %zu\n",th,thr.size());return 1;}
  maker(x,y);turns++; if(th>q){lost=true;break;}
  int k=q;for(auto&e:thr){breaker(e.first,e.second);k--;} if(th+2*h+2*r>q)over++;
  for(int z:{x,y})for(int i=0;i<h&&k>0&&du[z];i++){nuv[z]*=1-1.0/du[z];breaker(z,U[(size_t)z*n+R()%du[z]]);k--;}
  if(r)for(int z:{x,y}){int cnt=0;while(cnt<r&&k>0&&!risk[z].empty()){int w=risk[z].front();risk[z].pop_front();if(!S(z,w)){breaker(z,w);k--;cnt++;}}}
  gsum+=k;while(k>0&&greedy())k--;
  for(int z:{x,y}){ // only pairs at x,y can have increased; only |U| bound at x,y can have got worse
    int bb=-1;int*p=&U[(size_t)z*n];int16_t*t=&T[(size_t)z*n];for(int i=0;i<du[z];i++){int w=p[i];if(t[w]>bb)bb=t[w];if(t[w]>ub[w])ub[w]=t[w];if(t[w]>maxth){maxth=t[w];thx=d[z]/(db)q;thy=d[w]/(db)q;}
      if(t[w]>th2&&d[z]>=0.3*q&&d[w]>=0.3*q){th2=t[w];t2x=d[z]/(db)q;t2y=d[w]/(db)q;} if(r&&t[w]>=risk_t*X*q&&!isr[z][w]){isr[z][w]=isr[w][z]=1;risk[z].push_back(w);risk[w].push_back(z);size_t al=0;for(int o:risk[z])al+=!S(z,o);maxq=max(maxq,al);}}ub[z]=bb;
    if(du[z]){db s=d[z]/(db)q;db w0=s<X?(X-s)*(1-s)/X:0;db e=du[z]/(db)n-w0;{db n0=s<X?(X-s)/(X*(1-s)):0;if(nuv[z]-n0>exn){exn=nuv[z]-n0;exnx=s;}} if(e>exU){exU=e;exUx=s;}int kb=min(11,(int)(s*10));exb[kb]=max(exb[kb],e);}}
 }
 printf("n=%d q=%d b=%.3f X=%.3f h=%d lq=%.2f ef=%.2f r=%d mk=%d(%.1f,%.2f,%.1f) turns=%d%s | maxth/q=%.3f (levels %.2f,%.2f) th/X=%.3f two-sided=%.3f(%.2f,%.2f) | dmax/q=%.3f | max(U/n-W0)=%.3f at x=%.2f, x>=.2: %.3f | max(nu-nu0)=%.3f at x=%.2f | riskyqueue=%zu maxth+2h+3r-q=%d over=%d %s t=%.0fs\n",n,q,be,X,h,lq,epsf,r,mk,p1,p2,p3,turns,E>0&&!lost?"(cut)":"",maxth/(db)q,thx,thy,maxth/(db)q/X,th2/(db)q,t2x,t2y,maxd/(db)q,exU,exUx,*max_element(exb.begin()+2,exb.end()),exn,exnx,maxq,maxth+2*h+3*r-q,over,lost?"MAKER_WINS":"breaker_ok",chrono::duration<db>(chrono::steady_clock::now()-t0).count());}
