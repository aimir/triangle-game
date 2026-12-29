// Rigorous upper bound sup M <= y0 for (A:M), written from the text of the paper.
// Reduction (exact): for fixed f,g,V_a,V_b the best t of a type A play and the best U are explicit, the rest is a branch and bound
// over the 4-cube x=(X_a,s_a,X_b,s_b), s=e^{-V}, f=X s, a=e^{-U} in [f,s].
// Rounding: every floating point operation is widened outwards by one ulp, exp/log by about 2-4 ulps.
#include <cstdio>
#include <cmath>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdlib>
#include <cstring>
using namespace std; typedef double D;
static const D INF=INFINITY;
static inline D up(D x){return nextafter(x,INF);} static inline D dn(D x){return nextafter(x,-INF);}
struct I{D l,h; I(D a=0):l(a),h(a){} I(D a,D b):l(a),h(b){}};
static inline I operator+(I a,I b){return I(dn(a.l+b.l),up(a.h+b.h));}
static inline I operator-(I a,I b){return I(dn(a.l-b.h),up(a.h-b.l));}
static inline I operator-(I a){return I(-a.h,-a.l);}
static inline D m0(D x,D y){return (x==0||y==0)?0:x*y;}
static inline I operator*(I a,I b){D p=m0(a.l,b.l),q=m0(a.l,b.h),r=m0(a.h,b.l),s=m0(a.h,b.h);
  return I(dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s))));}
static inline I hull(I a,I b){return I(min(a.l,b.l),max(a.h,b.h));}
static inline D lnl(D x){if(x<=0)return -INF; D r=log(x);return r-4e-16*fabs(r)-1e-300;} static inline D lnh(D x){if(x<=0)return -INF; D r=log(x);return r+4e-16*fabs(r)+1e-300;}
static inline I ln(I a){return I(lnl(a.l),lnh(a.h));}
static inline I ex(I a){D l=exp(a.l),h=exp(a.h);return I(l*(1-8e-16),h*(1+8e-16));}
static inline I sq(I a){return I(a.l<=0?0:dn(sqrt(a.l)),a.h<=0?0:up(sqrt(a.h)));}
static inline I inv(I a){return I(dn(1/a.h),a.l>0?up(1/a.l):INF);} // a>=0
static I dec(D x){return x==0?I(0):I(dn(x),up(x));}
struct R{I K,om,al,a1,ga,l,z; I ka,wz,ak,z7,c45,g4;};
static R mk(const array<I,15>&w,int o){R r;r.K=w[o];r.om=w[o+1];r.al=w[o+2];r.a1=w[o+3];r.ga=w[o+4];r.l=w[o+5];r.z=w[o+6];
  r.ka=r.K-r.al; if(r.ka.l<0)r.ka.l=0; r.wz=r.om*r.z; if(r.wz.l<0)r.wz.l=0; r.z7=I(7)*r.z; r.ak=ex(-r.z7); r.c45=I(4)-I(5)*r.a1; r.g4=I(4)*r.ga; return r;}
// N at a point g, enclosure; N nonincreasing in g
static I Npt(const R&r,D g){ if(g>=1)return I(0); if(g<=0)return I(1); I G(g); I n=(I(1)-G)+r.ga*G*ln(G); if(n.l<0)n.l=0; return n;}
static I Nb(const R&r,I g){I a=Npt(r,g.h),b=Npt(r,g.l);return I(a.l,b.h);}
// type A value as function of Q>=0 (nonincreasing): k/2-sqrt(kQ) if Q<=k, else -Q/2
static I psA(const R&r,D Q){ // enclosure at the point Q
  I q(Q); I u=I(0.5)*r.ka-sq(r.ka*q), v=I(-0.5)*q;
  if(Q<=r.ka.l)return u; if(Q>=r.ka.h)return v; return hull(u,v);}
static I tBpt(const R&r,D g){ // (K-al)-(4-5a1)(1-g)+4 ga L(g), nondecreasing in g
  if(g<=0)return r.ka-r.c45; if(g>=1)return r.ka; I G(g);return r.ka-r.c45*(I(1)-G)-r.g4*G*ln(G);}
// Psi for the row r (type ty), box g, box gV = gamma_o*V_o ; also derivatives w.r.t. g and w.r.t. gV
struct P3{I v,dg,dq;};
static P3 Psi(const R&r,int ty,I g,I gV,bool der){
  P3 p;
  if(ty==0){I n=Nb(r,g); D ql=dn(n.l+gV.l); if(ql<0)ql=0; D qh=up(n.h+gV.h); 
    p.v.h=psA(r,ql).h; p.v.l=qh==INF?-INF:psA(r,qh).l;
    if(der){ // dPsi/dQ in [-1/2 sqrt(k/Q) or -1/2]: nondecreasing in Q, <= -1/2
      auto d=[&](D q)->I{ if(q<=0)return I(-INF,-0.5); I s=I(-0.5)*sq(r.ka*inv(I(q))); return I(min(s.l,-0.5),min(s.h,-0.5));};
      p.dq=I(d(ql).l,-0.5); if(qh<INF)p.dq.h=d(qh).h;
      // N'(g)=-1+ga(1+ln g)
      I np=I(-1)+r.ga*(I(1)+ln(g)); p.dg=p.dq*np; if(p.dg.l<0)p.dg.l=0; }
  }else{ p.v=I(tBpt(r,g.l).l,tBpt(r,g.h).h)-I(4)*gV; 
    if(der){p.dq=I(-4); p.dg=r.c45-r.g4*(I(1)+ln(g));}}
  return p;}
// unconstrained maximiser a0 of a(a1+P)+l ln a+wz min(0,ln a+7z), as nondecreasing function of w=a1+P (point): enclosure
static I a0pt(const R&r,D w){ if(w>=0)return I(INF); I c(-w); I A=r.l*inv(c),B=(r.l+r.wz)*inv(c); // a0=median(A,ak,B)
  D lo=max(A.l,min(r.ak.l,B.l)),hi=max(A.h,min(r.ak.h,B.h)); return I(lo,hi);}
static inline D clampd(D a,D f,D s){return min(max(a,f),s);}
struct G4{I v,dP,df,ds;}; // value of part, derivatives wrt Psi,f,s
static D partUp(const R&r,I f,I s,D Ph){ // upper bound of al(1-f)-a1 s+max_{a in[f,s]}[a1 a+(a-f)P+l ln a+wz min(0,ln a+7z)], natural (monotone)
  D fs=Ph>=0?f.l:f.h; // (a-f)Ph <= (a-fs)Ph when a>=fs ; if Ph<0 and a<fs then use 0
  I a0(a0pt(r,dn(r.a1.h+Ph)).l,a0pt(r,up(r.a1.h+Ph)).h);
  // sup over a in [f.l,s.h] of F(a)=a1 a+ max(a-fs,0)*Ph + l ln a+wz min(0,ln a+7z)
  auto F=[&](D al,D ah)->D{ I la=ln(I(al,ah)); D k=up(la.h+r.z7.h); D t=r.a1.h*ah; t=up(t);
     D e; if(Ph>=0)e=up(up(ah-fs)*Ph); else {D q=dn(al-fs); e=q>0?up(q*Ph):0;}
     D u=la.h==-INF?((r.l.l>0||r.wz.l>0)?-INF:0):up(up((la.h<=0?r.l.l:r.l.h)*la.h)+(k<0?up(r.wz.l*k):0)); return up(up(t+e)+u);};
  D res;
  if(Ph>=0){res=F(s.h,s.h);} // increasing in a
  else{ // F concave piecewise: on a<=fs increasing, on a>=fs concave with maximiser clamp(a0)
    D lo=clampd(a0.l,min(fs,s.h),s.h),hi=clampd(a0.h,min(fs,s.h),s.h);
    res=F(lo,hi); }
  D t=up(r.al.h*up(1-f.l)); D q=dn(r.a1.l*s.l); return up(up(t-q)+res);
}
static G4 partDer(const R&r,I f,I s,I P){
  G4 o; I w=r.a1+P; D lo=clampd(a0pt(r,w.l).l,f.l,s.l),hi=clampd(a0pt(r,w.h).h,f.h,s.h); I a(min(lo,hi),hi);
  I e=a-f; e.l=max(e.l,0.0); e.h=max(e.h,0.0); o.dP=e;
  auto dP=[&](I x){ // P'(x)=w+l/x+wz/x[x<ak] (hull at kink)
    I ix=inv(x); I y=w+r.l*ix; if(x.l<r.ak.h){I c=r.wz*ix; if(x.h>=r.ak.l)c.l=0; y=y+c;} return y;};
  I lf(0),ls(0);
  if(lo<=f.h){I d=dP(f); lf=I(min(0.0,d.l),0); if(hi<=f.l&&false)lf.h=min(0.0,d.h);}
  if(hi>=s.l){I d=dP(s); ls=I(0,max(0.0,d.h));}
  // if a*=f certainly (derivative at f negative on the whole box and f<=s): sharper
  {I d=dP(f); if(d.h<0&&f.h<=s.l)lf=I(d.l,d.h); }
  {I d=dP(s); if(d.l>0&&f.h<=s.l)ls=I(d.l,d.h); }
  o.df=-r.al-P+lf; o.ds=ls-r.a1; return o;}
struct Box{D l[4],h[4];};
static R ra,rb; static int ta,tb; static D Y0;
static D valueUp(const D*l,const D*h){
  I Xa(l[0],h[0]),sa(l[1],h[1]),Xb(l[2],h[2]),sb(l[3],h[3]);
  I f=Xa*sa,g=Xb*sb; f.l=max(f.l,0.0);g.l=max(g.l,0.0);f.h=min(f.h,sa.h);g.h=min(g.h,sb.h);
  I gVa=ra.ga*(-ln(sa)),gVb=rb.ga*(-ln(sb)); gVa.l=max(gVa.l,0.0);gVb.l=max(gVb.l,0.0);
  I Pa=Psi(ra,ta,g,gVb,false).v,Pb=Psi(rb,tb,f,gVa,false).v;
  return up(partUp(ra,f,sa,Pa.h)+partUp(rb,g,sb,Pb.h));}
static bool meanBound(const Box&b,D&res,int&splitdim){
  I Xa(b.l[0],b.h[0]),sa(b.l[1],b.h[1]),Xb(b.l[2],b.h[2]),sb(b.l[3],b.h[3]);
  if(sa.l<=0||sb.l<=0)return false;
  I f=Xa*sa,g=Xb*sb; f.l=max(f.l,0.0);g.l=max(g.l,0.0);f.h=min(f.h,sa.h);g.h=min(g.h,sb.h);
  I gVa=ra.ga*(-ln(sa)),gVb=rb.ga*(-ln(sb)); gVa.l=max(gVa.l,0.0);gVb.l=max(gVb.l,0.0);
  P3 A=Psi(ra,ta,g,gVb,true),B=Psi(rb,tb,f,gVa,true);
  G4 a=partDer(ra,f,sa,A.v),c=partDer(rb,g,sb,B.v);
  // total derivatives
  I Ff=a.df+c.dP*B.dg, Fg=c.df+a.dP*A.dg;
  I d[4]; d[0]=sa*Ff; d[2]=sb*Fg;
  d[1]=Xa*Ff+a.ds-c.dP*B.dq*ra.ga*inv(sa);
  d[3]=Xb*Fg+c.ds-a.dP*A.dq*rb.ga*inv(sb);
  D x[4],ex=0,wo=-1; 
  for(int i=0;i<4;i++){ if(isnan(d[i].l)||isnan(d[i].h))return false;
    D L=b.l[i],H=b.h[i]; if(L==H){x[i]=L;continue;}
    if(d[i].l>=0)x[i]=H; else if(d[i].h<=0)x[i]=L; else { if(!isfinite(d[i].l)&&!isfinite(d[i].h))return false;
      if(!isfinite(d[i].l))x[i]=L; else if(!isfinite(d[i].h))x[i]=H; else {D th=d[i].h/(d[i].h-d[i].l); x[i]=min(H,max(L,L+th*(H-L)));} // equalise both sides
      D e1=up(d[i].h>0&&H>x[i]?up(H-x[i])*d[i].h:0),e2=up(d[i].l<0&&x[i]>L?up(x[i]-L)*(-d[i].l):0); D e=max(e1,e2); ex=up(ex+e); if(e>wo){wo=e;splitdim=i;}}
  }
  res=up(valueUp(x,x)+ex); return !isnan(res);}
int main(int argc,char**argv){
  int l0=atoi(argv[1]),l1=atoi(argv[2]); long cap=argc>3?atol(argv[3]):2000000000L;
  FILE*fp=fopen("../table.txt","r"); vector<array<I,15>>T; D v;
  while(true){array<I,15>w;bool ok=true;for(int i=0;i<15;i++){if(fscanf(fp,"%lf",&v)!=1){ok=false;break;}w[i]=dec(v);} if(!ok)break;T.push_back(w);}
  for(int li=l0;li<=l1;li++)for(int ty=0;ty<4;ty++){
    ta=ty&1;tb=ty>>1; ra=mk(T[li-1],1);rb=mk(T[li-1],8); Y0=T[li-1][0].l; if(argc>4)Y0=dn(Y0-atof(argv[4]));
    vector<Box>st; Box b0;for(int i=0;i<4;i++){b0.l[i]=0;b0.h[i]=1;} st.push_back(b0); long n=0,fail=0; D minw=1;
    while(!st.empty()){ Box b=st.back();st.pop_back(); n++;
      if(n>cap){fail=-1;break;}
      D nat=valueUp(b.l,b.h); if(nat<=Y0)continue;
      D mb=INF;int sd=-1; bool ok=meanBound(b,mb,sd); if(ok&&mb<=Y0)continue;
      D wmax=0;int wd=0;for(int i=0;i<4;i++){D w=b.h[i]-b.l[i]; if(w>wmax){wmax=w;wd=i;}}
      minw=min(minw,wmax);
      if(wmax<1e-7){fail++; if(fail<4)printf("  undecided box at Xa=%.9f sa=%.9f Xb=%.9f sb=%.9f nat-y0=%.3e mean-y0=%.3e\n",b.l[0],b.l[1],b.l[2],b.l[3],nat-Y0,mb-Y0); if(fail>1000)break; continue;}
      int k=wd; if(ok&&sd>=0&&b.h[sd]-b.l[sd]>0.25*wmax)k=sd;
      D m=0.5*(b.l[k]+b.h[k]); Box c=b;c.h[k]=m;b.l[k]=m;st.push_back(c);st.push_back(b);
    }
    printf("line %2d type %c%c: %s%s, boxes %ld, smallest width %.2e%s\n",li,"AB"[ta],"AB"[tb],fail==0?"PROVED M<=y0":(fail<0?"box limit reached":"UNDECIDED"),argc>4?" (y0 lowered)":"",n,minw,""); fflush(stdout);
  }
}
