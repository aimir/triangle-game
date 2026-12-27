// Vertex game, version 2.  As reach.cpp, plus
//  (a) bank B: V = Y+B <= target.  Of the passive gain P=nu_u U_v-O at most A(y)nu_u is banked, the rest may be spent on random claims;
//      a forced claim on a w of low weight takes the difference out of B while B>0.
//  (b) "similar claims" constraint: the greedy claims of v land on vertices like its partners, so for every z:  b*int_{partners open to z} g <= |U_z|.
//      So T_v(z) <= Theta_v(|U_z|) = max measure of partners with b*int g <= |U_z| (partners with the smallest g first).
#include <bits/stdc++.h>
using namespace std; typedef double D; const int H=16;
D b=2.02,a0=.3,AP=1,KP=10,GOAL=1;int USEB=1; mt19937_64 rg; D rnd(){return uniform_real_distribution<D>(0,1)(rg);}
struct S{D y=0,nu=1,Y=1,U=1,B=0;array<float,H> h{};int par=-1,pu=-1;D ps=0,pt=0,pO=0,pf=0,pl=0,sg=0,sh=0;}; // h[k]: level gained at plays with g/nu_u in [k/H,(k+1)/H)
D tgt(D y){return 1-b/2*(2*y-y*y);} D A(D y){return a0*pow(max(0.,1-y),AP);}
D Y0=.3,Y1=.7,NM=.85,TH=1; // target survival N(y): 1 up to Y0, linear down to NM at Y1, then constant
D N(D y){return y<=Y0?1:y>=Y1?NM:1-(1-NM)*(y-Y0)/(Y1-Y0);}
D Theta(const S&v,D m){if(!USEB)return 1e9;D s=0;for(int k=0;k<H;k++){D c=b*(k+.25)/H,q=v.h[k];if(q*c>m)return s+m/c;s+=q;m-=q*c;}return s;}
D Tm(const S&u,const S&v){return min(v.nu*u.y,Theta(u,v.U));} // largest T_u(v)
long shorts=0;
D cw(const S&v,D t){return v.U-v.Y>1e-6?min(1.,max(0.,1-v.y+t)):1;}
bool step(S&v,const S&u,D ls,D lt,D lO,D fv,D fu,D dl){
  D s=ls*Tm(u,v),t=lt*Tm(v,u);if(s+t>1){D z=1/(s+t);s*=z;t*=z;} // Maker stops at S=1
  D Om=min(v.nu*u.U,u.nu*v.U),O=lO*Om;D f_v=(v.U-v.Y)>1e-4?1-fv*min(1.,v.y):1,f_u=(u.U-u.Y)>1e-4?1-fu*min(1.,u.y):1;
  // B is used for C = credit spent so far.  V = max(U-C, Y) <= tgt.
  D F=1-s-t;const S*q[2]={&v,&u};D nn[2]={u.nu,v.nu},ss[2]={s,t},tt[2]={t,s},ff[2]={f_v,f_u},cc[2],ee[2],R[2],P[2],h[2],cr[2]={0,0};
  P[0]=max(0.,u.nu*v.U-O);P[1]=max(0.,v.nu*u.U-O);
  for(int z=0;z<2;z++){const S&x=*q[z];D y=x.y,a=x.U-x.Y;bool r1=a>x.B+1e-9;D V=r1?x.U-x.B:x.Y;
   if(r1||a<1e-9){cc[z]=ee[z]=1;R[z]=nn[z]*(1-y)+KP*(V-tgt(y))/b-ss[z];}
   else{cc[z]=min(1.,max(1-y+tt[z],1e-6));ee[z]=max(x.Y/x.U,1e-6);R[z]=(b*nn[z]*(1-y)+KP*(V-tgt(y))-P[z])/b-ss[z]*ff[z];P[z]=0;}
   D Nn=N(y);h[z]=x.nu>Nn-1e-9&&y>=Y0?x.U/(b*x.nu)*(nn[z]*(N(y)-N(y+.01))/.01+KP*max(0.,x.nu-Nn)):0;}
  auto gn=[&](){return max(0.,max((R[0]-cr[0]/b-ee[0]*h[0])/cc[0],(R[1]-cr[1]/b-ee[1]*h[1])/cc[1]));};
  D g=gn();if(g+h[0]+h[1]>F){ // spend credit, as little as needed
    D lo=0,hi=1,p0=TH*P[0],p1=TH*P[1];auto set=[&](D l){cr[0]=l*p0;cr[1]=l*p1;return gn()+h[0]+h[1]<=F;};
    if(set(1)){for(int k=0;k<18;k++){D m=(lo+hi)/2;if(set(m))hi=m;else lo=m;}set(hi);
      for(int z=0;z<2;z++){D gg=F-h[0]-h[1];cr[z]=min(cr[z],max(0.,b*(R[z]-ee[z]*h[z]-cc[z]*gg)));}g=gn();}
    else{ // not enough credit: scale the random claims down
      D h0=h[0],h1=h[1];lo=0;hi=1;auto st=[&](D l){h[0]=l*h0;h[1]=l*h1;return gn()+h[0]+h[1]<=F;};if(!st(0)){g=F;h[0]=h[1]=0;if(gn()>F+1e-6)shorts++;}else{for(int k=0;k<18;k++){D m=(lo+hi)/2;if(st(m))lo=m;else hi=m;}st(lo);g=gn();}}}
  D rest=F-g-h[0]-h[1];if(rest>0)g+=rest;D hv=h[0];
  D Pv=max(0.,u.nu*v.U-O);v.Y+=(-b*(g*cw(v,t)+hv*v.Y/v.U+s*f_v)-Pv)*dl;v.B+=cr[0]*dl;
  v.h[min(H-1,(int)(H*g/max(u.nu*v.nu,1e-9)))]+=u.nu*dl;v.nu*=exp(-b*hv/v.U*dl);v.U-=b*(g+hv+s)*dl;v.y+=u.nu*dl;v.sg+=g*dl;v.sh+=hv*dl;
  if(v.Y>v.U)v.Y=v.U;D lo=v.U*(1-min(1.,v.y));if(v.Y<lo)v.Y=lo;return v.U>1e-3&&v.Y>1e-4;}
int main(int c,char**a){if(c>1)b=atof(a[1]);if(c>2)Y0=atof(a[2]);if(c>3)Y1=atof(a[3]);if(c>6)NM=atof(a[6]);if(c>7)TH=atof(a[7]);D sec=c>4?atof(a[4]):20;if(c>5)rg.seed(atoi(a[5]));int pr=c>8?atoi(a[8]):0;D ct=c>9?atof(a[9]):.05,stop=c>10?atof(a[10]):9;
  vector<S> R;R.push_back(S());unordered_map<long,int> cell;auto key=[&](const S&x){long i=min(59.,x.y*40),j=min(19.,x.nu*19.999),k=min(19.,x.U*20),l=min(7.,x.Y/x.U*7.99),m=min(4.,x.B*40);return (((i*100+j)*100+k)*100+l)*10+m;};cell[key(R[0])]=0;
  const int NG=50;vector<int> fr(NG,-1);fr[0]=0;D best=0;int bi=0,bj=0;clock_t t0=clock();long it=0;
  auto Spair=[&](const S&v,const S&w){D p=Tm(v,w),q=Tm(w,v);return p+q-5*max(0.,ct-min(p,q));};
  auto pickst=[&](){D z=rnd();if(z<.35){int k=rg()%NG;while(fr[k]<0)k=rg()%NG;return fr[k];}if(z<.4)return 0;if(z<.5)return rnd()<.5?bi:bj;if(z<.6)return (int)(R.size()-1-rg()%min<size_t>(R.size(),200));return (int)(rg()%R.size());};
  while((clock()-t0)/(D)CLOCKS_PER_SEC<sec&&best<stop){it++;int i=pickst(),j=pickst();
    S v=R[i];const S u=R[j];auto pick=[&](){D q=rnd();return q<.45?1.:q<.7?0.:rnd();};D ls=pick(),lt=pick(),lO=pick(),fv=pick(),fu=pick(),L=.02+.1*rnd();if(rnd()<.3)L*=4;bool ok=true;int n=max(1,(int)(L/.004));
    for(int k=0;k<n&&ok;k++)ok=step(v,u,ls,lt,lO,fv,fu,L/n);if(!ok)continue;v.par=i;v.pu=j;v.ps=ls;v.pt=lt;v.pO=lO;v.pf=fv;v.pl=L;
    long k=key(v);auto f=cell.find(k);int yb=min(NG-1.,v.y*40);bool nw=f==cell.end()||v.nu>R[f->second].nu+.01,el=fr[yb]<0||v.nu>R[fr[yb]].nu+1e-6;D sb=0;int sj=0;
    for(int q=0;q<NG;q++)if(fr[q]>=0){D s=Spair(v,R[fr[q]]);if(s>sb)sb=s,sj=fr[q];}for(int q=0;q<30;q++){int w=rg()%R.size();D s=Spair(v,R[w]);if(s>sb)sb=s,sj=w;}
    if(!nw&&!el&&sb<=best)continue;R.push_back(v);int id=R.size()-1;if(nw)cell[k]=id;if(el)fr[yb]=id;if(sb>best)best=sb,bi=id,bj=sj;}
  printf("beta %.4f N=1..%.2f on [%.2f,%.2f] th %.2f ct %.2f: best S = %.4f  states %zu steps %ld short %ld\n",b,NM,Y0,Y1,TH,ct,best,R.size(),it,shorts);
  if(pr){printf("frontier (level:largest nu):");for(int k=0;k<NG;k+=2)if(fr[k]>=0)printf(" %.2f:%.2f",R[fr[k]].y,R[fr[k]].nu);puts("");
   for(int e:{bi,bj}){printf("state %d history (newest first)\n",e);int k=e,m=0;while(k>=0&&m++<16){S&x=R[k];printf("  y %.3f nu %.3f Y %.3f U %.3f B %.3f tgt %.3f G %.2f H %.2f",x.y,x.nu,x.Y,x.U,x.B,tgt(x.y),x.sg,x.sh);if(x.pu>=0){S&u=R[x.pu];printf(" | L %.3f with %d: y %.3f nu %.3f Y %.3f U %.3f B %.3f s %.2f t %.2f O %.2f f %.2f",x.pl,x.pu,u.y,u.nu,u.Y,u.U,u.B,x.ps,x.pt,x.pO,x.pf);}puts("");k=x.par;}}}
}
