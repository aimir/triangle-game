// Real board (all pairs stored). Fast stars against one class J; Breaker: threats first, then all free claims at the star w, pair wy' with y' uniform in a set X of open partners of w in J.
// rule 0: X = all open partners in J.  rule 1 (rule Q of link2.tex): X = those with need D-c >= max - h.  rule 2 (same need): X = those with |need - need of the played leaf| <= h/2 (all if none).
// rule 3: as rule 1 but the potential of w is included: e^{need/u}+e^{need_w/u} >= (1-kap) * largest, u = h/kap.
// rule 4 (rule M of link2.tex): X = the current class of the played leaf; classes are only refined, after every h pump stars, by the rounded value of need/h; needs and classes are kept in stage 2.
// Maker: two stages; in each: pump T1+T2, pump T1, then a star of level 1/2 on the untouched set P. The second centre lies in P. At the end he plays the pair of the two centres.
// g++ -O3 -march=native -o pump pump.cpp ; ./pump rule n beta h/n a seed [t1 t2 [pump factor]]
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u64;
static u64 s0=1,s1=2;static inline u64 rnd(){u64 a=s0,b=s1;s0=b;a^=a<<23;s1=a^b^(a>>17)^(b>>26);return s1+b;}static inline int ri(int n){return (int)(((__uint128_t)rnd()*n)>>64);}
int n,q,rule;double bet,H,a_,kap=.1;vector<u64>bd;int Wd;
static inline bool cl(int i,int j){return bd[(size_t)i*Wd+(j>>6)]>>(j&63)&1;}static inline void st(int i,int j){bd[(size_t)i*Wd+(j>>6)]|=1ull<<(j&63);bd[(size_t)j*Wd+(i>>6)]|=1ull<<(i&63);}
vector<vector<int>>N;vector<double>D;vector<int>c;vector<int>lab;vector<double>off;long long freeat=0,turns=0;double mxneed;
bool win=false;
// one play; returns threats
int play(int w,int y,vector<int>&UL,double&needw){ // UL: list of J (lazy deletion of closed pairs)
 int th=0;st(w,y);vector<pair<int,int>>f;for(int z:N[w])if(!cl(z,y))f.push_back({z,y});for(int z:N[y])if(!cl(z,w))f.push_back({z,w});th=f.size();N[w].push_back(y);N[y].push_back(w);turns++;
 if(th>q){win=true;return th;}for(auto&p:f)st(p.first,p.second);int g=q-th;D[y]+=(1-a_)*g;double ref=D[y]-c[y];needw+=(1-a_)*g;
 size_t k=0;double M=-1e18;for(size_t i=0;i<UL.size();i++)if(!cl(w,UL[i])){UL[k++]=UL[i];M=max(M,D[UL[i]]-c[UL[i]]);}UL.resize(k);
 // candidate list for this turn (needs change by at most 1 during a turn, so thresholds are fixed per turn)
 static vector<int>X;X.clear();double u=H/kap;for(int z:UL){double e=D[z]-c[z];bool ok=rule==0||(rule==1&&e>=M-H)||(rule==2&&fabs(e-ref)<=H/2)||(rule==4&&lab[z]==lab[y])||(rule==3&&exp((e-M)/u)>=1-kap*(1+exp((needw-M)/u)));if(ok)X.push_back(z);}
 if((int)X.size()<g){vector<int>Y;for(int z:UL)if(find(X.begin(),X.end(),z)==X.end())Y.push_back(z);while((int)X.size()<g&&!Y.empty()){int i=ri(Y.size());X.push_back(Y[i]);Y[i]=Y.back();Y.pop_back();}}
 for(int i=0;i<g&&!X.empty();i++){int j=ri(X.size());int z=X[j];X[j]=X.back();X.pop_back();st(w,z);c[z]++;needw-=1;freeat++;}
 return th;}
void split(int body){map<pair<int,int>,int>m;for(int i=0;i<body;i++){auto k=make_pair(lab[i],(int)lround((off[i]+D[i]-c[i])/H));auto it=m.emplace(k,(int)m.size()).first;lab[i]=it->second;}}
int main(int ac,char**av){rule=atoi(av[1]);n=atoi(av[2]);bet=atof(av[3]);H=atof(av[4])*n;a_=atof(av[5]);s0=atoi(av[6])*7919+13;s1=0x9E3779B97F4A7C15ull;for(int i=0;i<20;i++)rnd();double t1=ac>7?atof(av[7]):.82,t2=ac>8?atof(av[8]):.13,pf=ac>9?atof(av[9]):1;
 q=ceil(sqrt(bet*n));Wd=(n+63)/64;bd.assign((size_t)n*Wd,0);for(int i=0;i<n;i++)st(i,i);N.resize(n);lab.assign(n,0);off.assign(n,0);
 // vertices: [0,n1) T1, [n1,n2) T2, [n2,body) P, then the pump centre and the two centres. One vertex plays the part of all pump centres: its row is cleared before each star.
 int body=n-4;int n1=t1*body,n2=(t1+t2)*body;int cA=n-1,cB=n-2,pc=n-3;D.assign(n,0);c.assign(n,0);vector<int>Jl;for(int i=0;i<body;i++)Jl.push_back(i);vector<char>used(n,0);
 int centre[2]={cA,cB};long long pumpt=0;
 for(int s=0;s<2;s++){for(int i=0;i<n;i++)off[i]+=D[i]-c[i];fill(D.begin(),D.end(),0);fill(c.begin(),c.end(),0);long long stars=0;double mx=0;
  if(true)for(int ph=0;ph<2;ph++){int lim=ph?n1:n2;double goal=pf*(ph?1.85*H:.97*H);vector<int>nd;for(int i=0;i<lim;i++)nd.push_back(i);int stop=.01*n;
   while(true){size_t k=0;for(int y:nd)if(D[y]<goal)nd[k++]=y;nd.resize(k);if((int)k<=stop)break;
    // fresh centre pc: clear its row
    for(int z=0;z<n;z++)if(z!=pc){bd[(size_t)pc*Wd+(z>>6)]&=~(1ull<<(z&63));bd[(size_t)z*Wd+(pc>>6)]&=~(1ull<<(pc&63));}
    for(int z:N[pc]){auto&v=N[z];v.erase(remove(v.begin(),v.end(),pc),v.end());}N[pc].clear();
    vector<int>UL=Jl;double nw_=0;int tr=0;for(int i=0;i<q/10&&tr<2000;){int y=nd[ri(nd.size())];tr++;if(D[y]>=goal||cl(pc,y))continue;tr=0;play(pc,y,UL,nw_);i++;pumpt++;}stars++;
    for(int z:N[pc]){auto&v=N[z];v.erase(remove(v.begin(),v.end(),pc),v.end());}N[pc].clear();if(rule==4&&stars%max(1,(int)H)==0)split(body);}}
  for(int i=0;i<body;i++)mx=max(mx,(rule==4?off[i]:0)+D[i]-c[i]);if(rule==4)split(body);
  int w=centre[s];vector<int>UL=Jl,Pl;for(int i=n2;i<body;i++)if(!used[i]&&!cl(w,i))Pl.push_back(i);double needw=0;int d=0;while(d<q/2+1&&!Pl.empty()&&!win){sort(Pl.begin(),Pl.end(),[&](int x,int y){return D[x]-c[x]>D[y]-c[y];});while(!Pl.empty()&&cl(w,Pl.back()))Pl.pop_back();if(Pl.empty())break;int y=Pl.back();Pl.pop_back();used[y]=1;play(w,y,UL,needw);d++;}
  int o1=0,oP=0;for(int i=0;i<body;i++)if(!cl(w,i)){if(i<n1)o1++;if(i>=n2)oP++;}
  printf("  stage %d: pump stars %lld, largest need/h %.3f; star of degree %d (goal %d); open pairs of the star to T1 %.3f, to P %.3f\n",s+1,stars,mx/H,d,q/2+1,o1/(double)n1,oP/(double)(body-n2));if(rule==4)printf("  classes %d, share of the class with need above 2h: %.4f\n",1+*max_element(lab.begin(),lab.begin()+body),(double)count_if(Jl.begin(),Jl.end(),[&](int i){return off[i]+D[i]-c[i]>2*H;})/body);fflush(stdout);}
 int x=0;for(int z:N[cA])x+=!cl(z,cB);for(int z:N[cB])x+=!cl(z,cA);
 printf("rule %d n %d q %d beta %.2f h/n %.3f a %.3f: pair of the two centres open: %d, threats if Maker claims it: %d = %.3f q  -> %s; share of the game used by pumping %.4f\n",rule,n,q,bet,H/n,a_,!cl(cA,cB),x,x/(double)q,(!cl(cA,cB)&&x>q)?"MAKER WINS":"no win",pumpt/(n*(double)n/2/q));}
