// independent check of Prop. (certificate), written from the text of the paper only
#include <bits/stdc++.h>
using namespace std; typedef long double R;
const R UM=36;
vector<R> E0,ET; // knots
R etaf(R e){ for(size_t i=1;i<E0.size();i++) if(e<=E0[i]) return ET[i-1]+(ET[i]-ET[i-1])*(e-E0[i-1])/(E0[i]-E0[i-1]); return ET.back(); }
R nuOf(R r1){ // (1/r1) int_0^r1 2 eta^{-1}: integrate piecewise
  R s=0; for(size_t i=1;i<E0.size();i++){ if(ET[i-1]>=r1)break; R y2=min(r1,ET[i]); R e1=E0[i-1],e2=E0[i-1]+(E0[i]-E0[i-1])*(y2-ET[i-1])/(ET[i]-ET[i-1]); s+=(e1+e2)*(y2-ET[i-1]); } return s/r1; }
int m; vector<R> ph; R r1,nu,ka;
struct Row{ R et,sg,om,lN; vector<R> a,l,g; vector<array<R,3>> cor; vector<vector<R>> K; };
R phi(const Row&r,R z,R q){ R b=-1e30L; for(int i=0;i<m;i++) b=max(b,r.a[i]*z-r.l[i]-q*r.g[i]); return b; }
R pen(const Row&r,R U){ // min_{0<=y<=U} ka/2*om*y^2+lN(U-y)
  R c=ka*r.om; R y= c>0? min(U,r.lN/c):U; return c/2*y*y+r.lN*(U-y); }
R dpen(const Row&r,R U){ return min(ka*r.om*U,r.lN); }
// G integral int_0^U phi(e^-v;q)dv and int gamma of active line. Active lines found by sorting breakpoints: walk z from 1 down to e^-U
void Gint(const Row&r,R U,R q,R&I,R&W){ I=0;W=0; R z=1, zend=expl(-U); R u=0;
  // active at z slightly below 1
  auto act=[&](R z){ int k=0; R bv=-1e30L; for(int i=0;i<m;i++){ R v=r.a[i]*z-r.l[i]-q*r.g[i]; if(v>bv+1e-17L||(fabsl(v-bv)<=1e-17L&&r.a[i]<r.a[k])){ bv=max(bv,v);k=i;} } return k; };
  int k=act(1); int guard=0;
  while(true){ if(++guard>60) break; R zn=zend; int n=-1; R ck=r.l[k]+q*r.g[k];
    for(int i=0;i<m;i++) if(r.a[i]<r.a[k]){ R ci=r.l[i]+q*r.g[i]; if(ci<ck){ R t=(ck-ci)/(r.a[k]-r.a[i]); if(t>zn||(n>=0&&t==zn&&r.a[i]<r.a[n])){ zn=t;n=i;} } }
    if(zn>z) zn=z; R un= (n<0)?U:min(U,max(u,-logl(zn)));
    I+=r.a[k]*(z-zn)-ck*(un-u); W+=r.g[k]*(un-u); z=zn;u=un; if(n<0)break; k=n; } }
R Tf(const Row&r,int i,R g){ return g+((i<m-1&&g>0)?-r.g[i]*logl(g):0); }
R clg(R lo,int){return lo;}
// F: a-side closes with coefficient ca to f ; other to g with cb ; kind: gfree: g=e^-V, class j
struct Q{ const Row*a,*b; R f,g,ca,cb; bool gfree; int j; R Ka; R Xa; R Xb; };
long cnt=0;
R valF(const Q&c,R U,R V){ R x=expl(-U),y=expl(-V); R p=max((R)0,x-c.f)*c.ca,q=max((R)0,y-c.g)*c.cb; R I1,W1,I2,W2; Gint(*c.a,U,q,I1,W1);Gint(*c.b,V,p,I2,W2);
  R X=c.gfree? y+c.b->g[0]*0+ (c.j<m-1? c.a->g[c.j]*V:0)+c.Ka : c.Xa; return I1+I2-pen(*c.a,U)-pen(*c.b,V)+p*X+q*c.Xb; }
R worst=-1e30L;
bool cell(const Q&c,R U1,R U2,R V1,R V2,R y0,int d){ cnt++; R Um=(U1+U2)/2,Vm=(V1+V2)/2; R F=valF(c,Um,Vm); worst=max(worst,F-y0); if(F>y0) return false;
  R xh=expl(-U1),xl=expl(-U2),yh=expl(-V1),yl=expl(-V2);
  R ph_=max((R)0,xh-c.f)*c.ca,pl=max((R)0,xl-c.f)*c.ca,qh=max((R)0,yh-c.g)*c.cb,ql=max((R)0,yl-c.g)*c.cb; R t,WbH,WbL,WaH,WaL;
  Gint(*c.b,V2,pl,t,WbH);Gint(*c.b,V1,ph_,t,WbL);Gint(*c.a,U2,ql,t,WaH);Gint(*c.a,U1,qh,t,WaL);
  R gm=(c.gfree&&c.j<m-1)?c.a->g[c.j]:0; R Xh=c.gfree? yh+gm*V2+c.Ka:c.Xa, Xl=c.gfree? yl+gm*V1+c.Ka:c.Xa;
  // dU: phi_a(x;q)-pen' - ca x (X - Wb)
  auto mulmax=[&](R lo,R hi,R wl,R wh){ return max(max(lo*wl,lo*wh),max(hi*wl,hi*wh)); }; auto mulmin=[&](R lo,R hi,R wl,R wh){ return min(min(lo*wl,lo*wh),min(hi*wl,hi*wh)); };
  R A1=phi(*c.a,xl,qh)-dpen(*c.a,U2)-mulmax(c.ca*xl,c.ca*xh,Xl-WbH,Xh-WbL), A2=phi(*c.a,xh,ql)-dpen(*c.a,U1)-mulmin(c.ca*xl,c.ca*xh,Xl-WbH,Xh-WbL);
  R B1=phi(*c.b,yl,ph_)-dpen(*c.b,V2)-mulmax(c.cb*yl,c.cb*yh,c.Xb-WaH,c.Xb-WaL), B2=phi(*c.b,yh,pl)-dpen(*c.b,V1)-mulmin(c.cb*yl,c.cb*yh,c.Xb-WaH,c.Xb-WaL);
  if(c.gfree){ B1+=mulmin(pl,ph_,gm-yh,gm-yl); B2+=mulmax(pl,ph_,gm-yh,gm-yl);}
  R eu=max(fabsl(A1),fabsl(A2))*(U2-U1)/2, ev=max(fabsl(B1),fabsl(B2))*(V2-V1)/2; if(F+eu+ev<=y0) return true; if(d>80) return false;
  if(eu>=ev) return cell(c,U1,Um,V1,V2,y0,d+1)&&cell(c,Um,U2,V1,V2,y0,d+1); return cell(c,U1,U2,V1,Vm,y0,d+1)&&cell(c,U1,U2,Vm,V2,y0,d+1); }
void mk(Row&r,const R*y,R x){ r.et=y[0];r.sg=y[1];r.om=y[2];r.lN=y[3]; r.a.assign(y+4,y+4+m);r.l.assign(y+4+m,y+4+2*m);r.g.assign(y+4+2*m,y+4+3*m-1);r.g.push_back(0);
  bool ok=r.om>=0&&r.lN>=0; for(int i=0;i<m;i++) ok=ok&&r.a[i]>=0&&r.l[i]>=0&&r.g[i]>=0; if(!ok){puts("NEG");exit(1);}
  set<R> T={0,x}; for(size_t i=1;i<E0.size();i++){ if(E0[i]<x)T.insert(E0[i]); if(1-E0[i]<x)T.insert(1-E0[i]); }
  vector<array<R,3>> C={{0,0,1},{x,0,1},{x,x,1-x}}; for(R t:T){ R lo=etaf(min(t,1-t)); C.push_back({t,0,lo}); C.push_back({t,t,lo}); }
  r.cor.clear();r.K.clear(); for(auto&c:C){ R t=c[0],A=c[1],rho=c[2]; vector<R> K(m); for(int i=0;i<m;i++) K[i]=-r.et-r.sg*t+2*r.om*(t-A)-2*(1-A-rho)*r.a[i]+2*r.l[i]+2*nu*r.lN;
    if(rho<1e-15L){ for(int i=0;i<m;i++) for(R z:{i?ph[i-1]:(R)1,ph[i]}) if(K[i]+Tf(r,i,z)>-1e-9L){ printf("REC fails\n");exit(1);} } else { r.cor.push_back(c); r.K.push_back(K);} } }
int main(int ac,char**av){ // stdin: a1 a2 b1 b2 lines produced by own tree walk: box, r1, full, m, ph, mult
  int from=atoi(av[1]),to=atoi(av[2]); int nk; cin>>nk; E0={0};ET={0}; for(int i=0;i<nk;i++){R a,b;cin>>a>>b;E0.push_back(a);ET.push_back(b);} int nb;cin>>nb; int bad=0; R ml=1e30L;
  for(int b=0;b<nb;b++){ R a1,a2,b1,b2,ym;int full;cin>>a1>>a2>>b1>>b2>>ym>>r1>>full>>m; ph.assign(m,0);for(int i=0;i<m-1;i++)cin>>ph[i]; vector<R> y(2*(3+3*m)); for(auto&v:y)cin>>v; if(b<from||b>=to)continue;
    nu=nuOf(r1);ka=r1*(1-expl(-1/r1)); Row ra,rb; mk(ra,&y[0],full?1:a2); mk(rb,&y[3+3*m],b2);
    R am=0,gmx=0,Km=0,rm=1; for(Row*r:{&ra,&rb}){for(int i=0;i<m;i++){am=max(am,r->a[i]);gmx=max(gmx,r->g[i]);} for(size_t o=0;o<r->cor.size();o++){rm=min(rm,r->cor[o][2]);for(R k:r->K[o])Km=max(Km,fabsl(k));}}
    R tail=expl(-UM)*(2*am+2*(Km+1+2*gmx*(UM+5))/rm); R y0=1-ym-tail-1e-9L; bool ok=y0>=0; worst=-1e30L; long c0=cnt;
    if(ok){ Q c{&ra,&rb,0,0,0,0,false,0,0,0,0}; ok=cell(c,0,UM,0,UM,y0,0);} 
    for(int s=0;s<2&&ok;s++){ Row&A=s?rb:ra,&B=s?ra:rb; for(size_t o=0;o<A.cor.size()&&ok;o++){ R ca=1/(2*A.cor[o][2]); for(int j=0;j<m&&ok;j++){ R hi=j?ph[j-1]:1,lo=ph[j]; R V0=-logl(hi),V1=lo>0?-logl(lo):UM;
        Q c{&A,&B,0,0,ca,0,true,j,A.K[o][j],0,0}; ok=cell(c,0,UM,V0,V1,y0,0);
        for(R g:{hi,lo}) if(ok&&g<1){ Q c2{&A,&B,0,0,ca,0,false,j,0,Tf(A,j,g)+A.K[o][j],0}; ok=cell(c2,0,UM,0,g>0?-logl(g):UM,y0,0);} } } }
    vector<R> bd={0}; for(int i=0;i<m-1;i++)bd.push_back(ph[i]);
    auto X=[&](Row&A,int o,R g){ R b=-1e30L; for(int i=0;i<m;i++) if(g<=(i?ph[i-1]:(R)1)&&g>=ph[i]) b=max(b,Tf(A,i,g)+A.K[o][i]); return b; };
    for(R f:bd) for(R g:bd) for(size_t o=0;o<ra.cor.size()&&ok;o++) for(size_t w=0;w<rb.cor.size()&&ok;w++){ Q c{&ra,&rb,f,g,1/(2*ra.cor[o][2]),1/(2*rb.cor[w][2]),false,0,0,X(ra,o,g),X(rb,w,f)}; ok=cell(c,0,f>0?-logl(f):UM,0,g>0?-logl(g):UM,y0,0);} 
    ml=min(ml,-worst); if(!ok){bad++; printf("box %d [%Lg,%Lg]x[%Lg,%Lg] FAIL worst %Lg\n",b,a1,a2,b1,b2,worst);} else if(-worst<5e-4L) printf("box %d [%Lg,%Lg]x[%Lg,%Lg] margin(centres) %.3Lg cells %ld\n",b,a1,a2,b1,b2,-worst,cnt-c0); }
  printf("boxes %d-%d bad %d, smallest margin at centres %.3Lg, cells %ld\n",from,to,bad,ml,cnt); }
