// Test of the formula F used in verify.cpp: at the point where the largest value was found in each square,
// a history of one vertex is written down (small steps, explicit classes, explicit split of the hits) and
// M is computed from its definition in s1.tex. Prints the largest difference to F and the smallest y0-M.
#define HOOK hook
#include "verify.cpp"
static D worstDiff=0,smallest=1e300;static int cnt=0;
struct H{D p,f,sum;}; // sum: all terms of the row except those that contain the final height of the other row
// row r: other row ends with q=qo and height go (class io); U hits, then a closing to height f with corner c (or none)
static D rowM(const Row&r,D qo,D go,int io,D P,D f,const Cor*c,D&p,D&fin){
  D k=.5*(kap.l+kap.h),n=.5*(nu.l+nu.h),U=-log(P);const int N=200000;D h=1,du=U/N,M=0,uT=0,uN=0;
  D ys=r.om>0?min(U,r.lN/(k*r.om)):U; // the best split
  for(int s=0;s<N;s++){int b=0;D hm=h*exp(-du/2),bv=-1e300;for(int i=0;i<m;i++){D v=r.al[i]*hm-r.el[i]-qo*r.ga[i];if(v>bv){bv=v;b=i;}}
    D cl=h-h*exp(-du);h-=cl;M+=r.al[b]*cl-r.el[b]*du-r.ga[b]*qo*du;(uT<ys?uT:uN)+=du;}
  p=0;fin=h;
  if(c){D dr=h-f,rho=.5*(c->rho.l+c->rho.h),t=.5*(c->t.l+c->t.h),A=.5*(c->A.l+c->A.h);p=dr/(2*rho);fin=f;
    M+=p*(-r.eta-r.sig*t+2*r.om*(t-A)-2*(1-A-rho)*r.al[io]+2*r.el[io]+2*n*r.lN+(io<m-1?r.ga[io]*log(1/go):0));}
  M-=k/2*r.om*uT*uT+r.lN*uN;return M+p*go;}
static void hook(Row*R,vector<Cor>&Ea,vector<Cor>&Eb,D y0,D,D){
  const Prob&w=argW;int sw=argA==&R[1];const Row&x=R[sw],&y=R[1-sw];auto&Ex=sw?Eb:Ea;auto&Ey=sw?Ea:Eb;
  auto cls=[&](D z,int prefer){vector<int>v;for(int i=0;i<m;i++)if(z<=bhi(i)&&z>=blo(i))v.push_back(i);return v;};
  D bestM=-1e300,F=best;
  // all classes and corners compatible with the point; the largest M is taken
  D P=argP,Q=argQ;D fx,fy;
  auto same=[&](I a,I b){return a.l<=b.h&&b.l<=a.h;};
  vector<const Cor*>cx,cy;if(w.type==0)cx.push_back(0);else for(auto&c:Ex)if(c.tag&&same(c.rho,w.rho))cx.push_back(&c);
  if(w.type!=2)cy.push_back(0);else for(auto&c:Ey)if(c.tag&&same(c.rho,w.rhop))cy.push_back(&c);
  D ff=w.type==0?P:w.f,gg=w.type==2||w.type==1?w.g:Q;
  // p and q first
  D p=w.type==0?0:(P-w.f)/(w.rho.l+w.rho.h),q=w.type!=2?0:(Q-w.g)/(w.rhop.l+w.rhop.h);
  D ba=-1e300,bb=-1e300;
  for(auto*c:cx)for(int i:cls(gg,0)){D pp;ba=max(ba,rowM(x,q,gg,i,P,ff,c,pp,fx));}
  for(auto*c:cy)for(int i:cls(ff,0)){D qq;bb=max(bb,rowM(y,p,ff,i,Q,gg,c,qq,fy));}
  bestM=ba+bb;worstDiff=max(worstDiff,fabs(bestM-F));smallest=min(smallest,y0-bestM);cnt++;
  printf("M=%.7f F=%.7f diff %.1e | ",bestM,F,bestM-F);}
struct Pr{~Pr(){printf("testF: %d squares, largest |M-F| = %.2e, smallest y0-M = %.3e\n",cnt,worstDiff,smallest);}}pr;
