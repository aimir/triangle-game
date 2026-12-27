// Relaxed one-vertex problem for (D): x_r(A)^2 <= |A| (fluid local Breaker, beta=2). Heuristic search for the supremum of x_A/sqrt|A|.
// A has mass a; A^c has L cells of mass b_l. Partner classes c in A have profile del[c][l] on A^c with int_B del <= CAP*sqrt|B| for all B (this is (D) for the partner, earlier in time).
// A-play, class c: u' = -2 max(0,1-T_c-<del_c,v>), v_l' = -2 del_cl v_l, T_c = x0 + sum_c' x_c' exp(-2<del_c,del_c'>).  Outside play at cell l: b_l v_l' = -2(1-X).
// usage: relax L C P seed seconds amax [CAP [UW]]; S>=1 stops the play; with UW, S>=1 while u>UW scores 2+u
#include <bits/stdc++.h>
using namespace std;typedef double D;int L,C,P;D CAP=1,AM=1,UW=1e9;mt19937_64 rng;D U(){return uniform_real_distribution<D>(0,1)(rng);}D N(){return normal_distribution<D>(0,1)(rng);}
struct S{D a;vector<D>b;vector<vector<D>>d;vector<int>t;vector<D>u;};
S norm(S s){s.a=min(AM,max(1e-3,s.a));D t=0;for(auto&x:s.b){x=max(x,1e-2);t+=x;}for(auto&x:s.b)x*=(1-s.a)/t;
 for(auto&d:s.d){vector<int>o(L);iota(o.begin(),o.end(),0);for(auto&x:d)x=max(0.,x);sort(o.begin(),o.end(),[&](int i,int j){return d[i]>d[j];});D X=0,M=0,r=0;for(int l:o){X+=d[l]*s.b[l];M+=s.b[l];r=max(r,X/sqrt(M));}if(r>CAP)for(auto&x:d)x*=CAP/r;}for(auto&x:s.u)x=min(1.2,max(0.,x));return s;}
D sim(const S&s,int st,bool pr=false){D u=s.a,x0=0,xA=0;vector<D>v(L,1),x(C,0);D E[24][24];for(int c=0;c<C;c++)for(int e=0;e<C;e++){D g=0;for(int l=0;l<L;l++)g+=s.b[l]*s.d[c][l]*s.d[e][l];E[c][e]=exp(-2*g);}
 for(int p=0;p<P;p++){D h=s.u[p]/st;for(int k=0;k<st;k++){if(s.t[p]<C){int c=s.t[p];D T=x0,R=0;for(int e=0;e<C;e++)T+=x[e]*E[c][e];T+=h/2*E[c][c];for(int l=0;l<L;l++)R+=s.b[l]*s.d[c][l]*v[l]*exp(-s.d[c][l]*h);D q=1-T-R;if(q<=0){if(pr)printf("  S>=1 at u=%.5f xA=%.4f x0=%.4f\n",u,xA,x0);if(u>UW)return 2+u;return xA/sqrt(s.a);}D r=2*q*h;if(r>u){D f=u/r;xA+=f*h;return xA/sqrt(s.a);}
    u-=r;x[c]+=h;xA+=h;for(int l=0;l<L;l++)v[l]*=exp(-2*s.d[c][l]*h);}
   else{int l=s.t[p]-C;D X=x0+xA;if(X+h>=1)break;D r=(2*(1-X)*h-h*h)/s.b[l];if(r>v[l])break;v[l]-=r;x0+=h;}}
  if(pr){printf("  phase %d type %d dur %.3f: x0 %.3f xA %.3f u %.4f v",p,s.t[p],s.u[p],x0,xA,u);for(D q:v)printf(" %.3f",q);puts("");}}
 return xA/sqrt(s.a);}
S rnd(){S s;if(U()<.5&&C==L&&P>=C){s.a=U()*AM;for(int l=0;l<L;l++)s.b.push_back(1);for(int c=0;c<C;c++){vector<D>d(L,0.);d[c]=CAP*sqrt((double)L)*U();s.d.push_back(d);}for(int p=0;p<P;p++){s.t.push_back(p<C?p:rng()%C);s.u.push_back(.6/L*U());}return norm(s);}s.a=U()*AM;for(int l=0;l<L;l++)s.b.push_back(exp(N()));for(int c=0;c<C;c++){vector<D>d;D q=U()*3;for(int l=0;l<L;l++)d.push_back(U()<.3?0:q*exp(N()));s.d.push_back(d);}for(int p=0;p<P;p++){s.t.push_back(rng()%(C+L));s.u.push_back(U()*.5);}return norm(s);}
S mut(S s,D e){if(U()<.4)s.a*=exp(e*N());for(auto&x:s.b)if(U()<.4)x*=exp(e*N());for(auto&d:s.d)for(auto&x:d)if(U()<.4)x=x*exp(e*N())+(U()<.1?e*U():0);for(auto&x:s.u)if(U()<.4)x+=e*.4*N();if(e>.05&&U()<.2)s.t[rng()%P]=rng()%(C+L);return norm(s);}
int main(int c,char**v){L=atoi(v[1]);C=atoi(v[2]);P=atoi(v[3]);rng.seed(atoi(v[4]));D tl=atof(v[5]);AM=atof(v[6]);if(c>7)CAP=atof(v[7]);if(c>8)UW=atof(v[8]);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<D>(chrono::steady_clock::now()-t0).count();};vector<pair<D,S>>top;
 while(el()<tl){S g=rnd();D f=sim(g,30),e=.5;int bad=0;while(e>.003&&el()<tl){S h=mut(g,e);D q=sim(h,30);if(q>=f){if(q>f+1e-7)bad=0;f=q;g=h;}else bad++;if(bad>200){e*=.6;bad=0;}}top.push_back({sim(g,1000),g});}
 sort(top.begin(),top.end(),[](auto&a,auto&b){return a.first>b.first;});printf("L %d C %d P %d amax %.2f cap %.2f runs %zu:",L,C,P,AM,CAP,top.size());for(int i=0;i<(int)min<size_t>(8,top.size());i++)printf(" %.5f",top[i].first);puts("");
 S&s=top[0].second;printf(" a %.4f b",s.a);for(D x:s.b)printf(" %.4f",x);puts("");for(auto&d:s.d){printf(" del");D X=0;for(int l=0;l<L;l++){printf(" %.3f",d[l]);X+=d[l]*s.b[l];}printf("  level %.3f\n",X);}sim(s,2000,true);}
