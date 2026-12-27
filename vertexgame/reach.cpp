// "Vertex game": over-approximation of what Maker can do to ONE vertex, given that its partners are any states already reachable.
// State of v: y = weighted level, nu = survival under random claims at v, Y = weighted open mass, U = open mass.
// A play (u,v): s=T_u(v)<=nu_v x, t=T_v(u)<=nu_u y, O=|U_u ^ U_v|<=min(nu_v U_u, nu_u U_v), f = weight of the forced claims at v in [1-y,1]
// (1 if U=Y).  Breaker: forced s+t; the rest F=1-s-t is g (greedy, useful to both ends) + hu + hv (random).
//   dy=nu_u, dU=-b(g+hv+s), dY=-b(g(1-y+t)+hv Y/U+s f)-(nu_u U_v-O), dnu=-b hv nu/U   per unit of level.
// If all reachable pairs have nu_v x + nu_u y < 1, Breaker is safe in this relaxation.
#include <bits/stdc++.h>
using namespace std; typedef double D;
D b=2.02,a0=.3,KP=10,SPL=0; mt19937_64 rg; D rnd(){return uniform_real_distribution<D>(0,1)(rg);}
struct S{D y=0,nu=1,Y=1,U=1;int par=-1,pu=-1;D ps=0,pt=0,pO=0,pf=0,pl=0;};
D tgt(D y){return 1-b/2*(2*y-y*y);} D A(D y){return a0*max(0.,1-y);} D dAy(D y){return a0*(1-2*y);}
D nugoal(D y){return max(0.,1-y);}
struct Need{D c,e,R;bool fl;};
// need of v at a play with partner values: c g + e hv >= R
Need need(const S&v,D nuu,D s,D t,D O,D f){D y=v.y;Need n;D V1=v.U,V2=v.Y+A(y)*y;
  if(V1<=V2){n.c=n.e=1;n.R=nuu*(1-y)+KP*(V1-tgt(y))/b-s;}
  else{n.c=max(1-y+t,1e-6);n.e=max(v.Y/v.U,1e-6);n.R=(b*nuu*(1-y)+KP*(V2-tgt(y))-(nuu*v.U-O)+dAy(y)*nuu)/b-s*f;}
  n.fl=v.nu>nugoal(y);return n;}
bool alloc(const Need&p,const Need&q,D F,D&g,D&hp,D&hq,D wp,D wq){ // returns false when claims are short
  auto H=[&](const Need&n,D g){return max(0.,(n.R-g*n.c)/n.e);};auto T=[&](D g){return g+H(p,g)+H(q,g)-F;};bool ok=true;
  if(T(0)<=0)g=0;else{vector<D> cs={0,F};for(auto n:{&p,&q}){D x=n->R/n->c;if(x>0&&x<F)cs.push_back(x);}sort(cs.begin(),cs.end());ok=false;D bg=T(0),bc=0;
   for(size_t i=1;i<cs.size();i++){D g0=T(cs[i-1]),g1=T(cs[i]);if(g1<=0){g=cs[i-1]+(cs[i]-cs[i-1])*g0/(g0-g1);ok=true;break;}if(g1<bg)bg=g1,bc=cs[i];}
   if(!ok){g=bc;if(bg<1e-9)ok=true;}}
  if(!p.fl||!q.fl){D m=!p.fl&&!q.fl?F:max(p.fl?0:p.R/p.c,q.fl?0:q.R/q.c);g=min(F,max(g,m));}
  hp=H(p,g);hq=H(q,g);D l=F-g;if(hp+hq>l){D z=hp+hq>1e-12?l/(hp+hq):0;hp*=z;hq*=z;}else{D r=l-hp-hq;D A_=p.fl?wp:0,B_=q.fl?wq:0;if(A_+B_<=0)g+=r;else{hp+=r*A_/(A_+B_);hq+=r*B_/(A_+B_);}}
  return ok;}
int shorts=0;
// evolve v by dl against u; false if v dies or S>1
bool step(S&v,const S&u,D ls,D lt,D lO,D fv,D fu,D dl,D&Smax){
  D s=ls*v.nu*u.y,t=lt*u.nu*v.y;D St=s+t;Smax=max(Smax,St);if(St>1)return false;
  D Om=min(v.nu*u.U,u.nu*v.U),O=lO*Om;D av=v.U-v.Y,au=u.U-u.Y;D f_v=av>1e-4?1-fv*min(1.,v.y):1,f_u=au>1e-4?1-fu*min(1.,u.y):1;
  Need nv=need(v,u.nu,s,t,O,f_v),nu_=need(u,v.nu,t,s,O,f_u);D g,hv,hu;
  D wv=1,wu=1;if(SPL>0){wv=u.nu*v.U/max(1e-3,1-v.y);wu=v.nu*u.U/max(1e-3,1-u.y);}
  if(!alloc(nv,nu_,1-s-t,g,hv,hu,wv,wu))shorts++;
  D om=min(1.,1-v.y+t);D dY=-b*(g*om+hv*v.Y/v.U+s*f_v)-(u.nu*v.U-O),dU=-b*(g+hv+s);
  D n=v.nu*exp(-b*hv/v.U*dl);v.Y+=dY*dl;v.U+=dU*dl;v.y+=u.nu*dl;v.nu=n;if(v.Y>v.U)v.Y=v.U;D lo=v.U*(1-min(1.,v.y));if(v.Y<lo)v.Y=lo;
  return v.U>1e-3&&v.Y>1e-4;}
int main(int c,char**a){if(c>1)b=atof(a[1]);if(c>2)a0=atof(a[2]);D sec=c>3?atof(a[3]):20;if(c>4)rg.seed(atoi(a[4]));if(c>5)SPL=atof(a[5]);if(c>6)KP=atof(a[6]);
  vector<S> R;R.push_back(S());unordered_map<long,int> cell;auto key=[&](const S&x){long i=min(59.,x.y*50),j=min(24.,x.nu*24.999),k=min(24.,x.U*25),l=min(11.,x.Y/x.U*11.99);return ((i*100+j)*100+k)*100+l;};cell[key(R[0])]=0;
  const int NG=60;vector<int> fr(NG,-1);fr[0]=0;D best=0;int bi=0,bj=0;clock_t t0=clock();long it=0;
  auto lev={0.,1.};(void)lev;
  while((clock()-t0)/(D)CLOCKS_PER_SEC<sec){it++;int i;if(rnd()<.5){i=rg()%R.size();}else{int k=rg()%NG;while(fr[k]<0)k=rg()%NG;i=fr[k];}
    int j;D z=rnd();if(z<.3){int k=rg()%NG;while(fr[k]<0)k=rg()%NG;j=fr[k];}else if(z<.35)j=0;else j=rg()%R.size();
    S v=R[i];const S u=R[j];auto pick=[&](){D q=rnd();return q<.4?1.:q<.7?0.:rnd();};D ls=pick(),lt=pick(),lO=pick(),fv=pick(),fu=pick(),L=.02+.1*rnd();if(rnd()<.2)L*=3;D Sm=0;bool ok=true;int n=max(1,(int)(L/.002));
    for(int k=0;k<n&&ok;k++)ok=step(v,u,ls,lt,lO,fv,fu,L/n,Sm);if(!ok)continue;v.par=i;v.pu=j;v.ps=ls;v.pt=lt;v.pO=lO;v.pf=fv;v.pl=L;
    long k=key(v);auto f=cell.find(k);if(f==cell.end()){cell[k]=R.size();R.push_back(v);}else if(v.nu>R[f->second].nu+.003||(v.nu>R[f->second].nu-1e-9&&v.y>R[f->second].y+.002)){cell[k]=R.size();R.push_back(v);}
    else{int yb=min(NG-1.,v.y*50);if(fr[yb]>=0&&v.nu<=R[fr[yb]].nu)continue;R.push_back(v);}
    int id=R.size()-1,yb=min(NG-1.,v.y*50);if(fr[yb]<0||v.nu>R[fr[yb]].nu)fr[yb]=id;
    for(int q=0;q<NG;q++)if(fr[q]>=0){const S&w=R[fr[q]];D s=v.nu*w.y+w.nu*v.y;if(s>best)best=s,bi=id,bj=fr[q];}
  }
  printf("beta %.3f a0 %.2f split %.0f: best nu_v x + nu_u y = %.4f  states %zu steps %ld shortages %d\n",b,a0,SPL,best,R.size(),it,shorts);
  if(c>7){printf("frontier (level: largest nu):");for(int k=0;k<NG;k+=2)if(fr[k]>=0)printf(" %.2f:%.2f",R[fr[k]].y,R[fr[k]].nu);puts("");
   for(int e:{bi,bj}){printf("state %d history (newest first)\n",e);int k=e,m=0;while(k>=0&&m++<14){S&x=R[k];printf("  y %.3f nu %.3f Y %.3f U %.3f tgt %.3f",x.y,x.nu,x.Y,x.U,tgt(x.y));if(x.pu>=0){S&u=R[x.pu];printf(" | L %.3f with y %.3f nu %.3f Y %.3f U %.3f  s %.2f t %.2f O %.2f f %.2f",x.pl,u.y,u.nu,u.Y,u.U,x.ps,x.pt,x.pO,x.pf);}puts("");k=x.par;}}}
}
