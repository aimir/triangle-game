// Pure-local Breaker, fluid limit. Types i (mass m_i), Maker density d_ij, open fraction W_ij.
// Play (i,j) by dd: d_ij+=dd; W_ij -= BT*(1-S_ij)*dd (free claims stay on the same pair of types);
// forced: W_jk -= BT*m_i*d_ik*W_jk*dd, W_ik -= BT*m_j*d_jk*W_ik*dd.  S_ij = sum_k m_k (d_ik W_kj + d_jk W_ki).
// Value of a schedule: max over plays of W_ij at the moment S_ij reaches 1 (virtual W<0 allowed on the last play);
// if S never reaches 1: -(1-S) - 1 style penalty. Maker wins iff value > 0. The star gives exactly 0 at BT=2.
#include <bits/stdc++.h>
using namespace std; typedef double D;
static const int KM=12; int K,P; D BT=2,CM=0; 
struct G{ vector<D> m; vector<int> a,b; vector<D> u; };  // u = level increase of the smaller-mass endpoint
mt19937_64 rng;
D U(){return uniform_real_distribution<D>(0,1)(rng);} D N(){return normal_distribution<D>(0,1)(rng);}
struct R{D v; int ph; D x,y,W,ta,tb;};
R sim(const G&g,int st,bool pr=false){
  D d[KM][KM]={},W[KM][KM]; const D*m=g.m.data(); for(int i=0;i<K;i++)for(int j=0;j<K;j++)W[i][j]=1;
  R best{-9,-1,0,0,0,0,0};
  auto Sf=[&](int i,int j,D&ta,D&tb){ta=tb=0;for(int k=0;k<K;k++){ta+=m[k]*d[i][k]*W[k][j];tb+=m[k]*d[j][k]*W[k][i];}return ta+tb;};
  auto lev=[&](int i){D x=0;for(int k=0;k<K;k++)x+=m[k]*d[i][k];return x;};
  for(int p=0;p<P;p++){
    int i=g.a[p],j=g.b[p]; D tot=g.u[p]/max(m[i],m[j]); // level of the smaller class rises by u: d = u/m_other
    D dd=tot/st,ta,tb; 
    // virtual continuation: try finishing here: copy state, continue with virtual W until S=1 or level>1.5
    {
      D d2[KM][KM],W2[KM][KM]; memcpy(d2,d,sizeof d);memcpy(W2,W,sizeof W);
      D mx=1.2/max(m[i],m[j]),h=mx/st; D Smax=-1;
      for(int s=0;s<st;s++){ // uses W_ij possibly negative
        ta=tb=0;for(int k=0;k<K;k++){D w1=max(W2[k][j],0.),w2=max(W2[k][i],0.);ta+=m[k]*d2[i][k]*w1;tb+=m[k]*d2[j][k]*w2;}
        D S=ta+tb; if(S>Smax)Smax=S; 
        if(S>=1){D v=W2[i][j]; if(min(ta,tb)<CM)v=-1-(CM-min(ta,tb)); if(v>best.v){best={v,p,0,0,v,ta,tb};for(int k=0;k<K;k++){best.x+=m[k]*d2[i][k];best.y+=m[k]*d2[j][k];}}break;}
        if(W2[i][j]<-1.)break;
        D fr=BT*(1-S)*h; D wi[KM],wj[KM];
        for(int k=0;k<K;k++){D c=(k==j)?2:1;wj[k]=(c)*BT*m[i]*d2[i][k]*max(W2[j][k],0.)*h; D e=(k==i)?2:1; wi[k]=e*BT*m[j]*d2[j][k]*max(W2[i][k],0.)*h;}
        if(i==j){for(int k=0;k<K;k++){D q=(k==i?2:1)*BT*m[i]*d2[i][k]*max(W2[i][k],0.)*h; W2[i][k]-=q; if(k!=i)W2[k][i]=W2[i][k];}}
        else{ // pairs (j,k), (i,k); the (i,j) entry collects both
          D wij=BT*(m[i]*d2[i][i]+m[j]*d2[j][j])*max(W2[i][j],0.)*h;
          for(int k=0;k<K;k++){if(k!=i){W2[j][k]-=wj[k];if(k!=j)W2[k][j]=W2[j][k];} if(k!=j){W2[i][k]-=wi[k];if(k!=i)W2[k][i]=W2[i][k];}}
          W2[i][j]-=wij;W2[j][i]=W2[i][j];}
        W2[i][j]-=fr; if(i!=j)W2[j][i]=W2[i][j];
        d2[i][j]+=h; if(i!=j)d2[j][i]=d2[i][j];
      }
      if(Smax<1&&-2+Smax>best.v)best={-2+Smax,p,0,0,0,0,0};
    }
    for(int s=0;s<st;s++){
      D S=Sf(i,j,ta,tb); if(S>=1||W[i][j]<=0)break; D h=dd;
      D wi[KM],wj[KM];D fr=BT*(1-S)*h;
      if(i==j){for(int k=0;k<K;k++){D q=(k==i?2:1)*BT*m[i]*d[i][k]*W[i][k]*h;W[i][k]=max(0.,W[i][k]-q);if(k!=i)W[k][i]=W[i][k];}}
      else{for(int k=0;k<K;k++){wj[k]=(k==j?2:1)*BT*m[i]*d[i][k]*W[j][k]*h;wi[k]=(k==i?2:1)*BT*m[j]*d[j][k]*W[i][k]*h;}
        D wij=BT*(m[i]*d[i][i]+m[j]*d[j][j])*W[i][j]*h;
        for(int k=0;k<K;k++){if(k!=i){W[j][k]=max(0.,W[j][k]-wj[k]);if(k!=j)W[k][j]=W[j][k];}if(k!=j){W[i][k]=max(0.,W[i][k]-wi[k]);if(k!=i)W[k][i]=W[i][k];}}
        W[i][j]=max(0.,W[i][j]-wij);W[j][i]=W[i][j];}
      W[i][j]=max(0.,W[i][j]-fr);W[j][i]=W[i][j]; d[i][j]+=h;if(i!=j)d[j][i]=d[i][j];
    }
    if(pr){printf(" after (%d,%d) u=%.3f: x=",i,j,g.u[p]);for(int k=0;k<K;k++)printf("%.3f ",lev(k));printf(" W=");for(int a=0;a<K;a++){for(int b=0;b<=a;b++)printf("%.2f ",W[a][b]);printf("| ");}puts("");}
  }
  return best;
}
G rnd(){G g;g.m.resize(K);D s=0;for(auto&x:g.m){x=exp(1.5*N());s+=x;}for(auto&x:g.m)x/=s;for(int p=0;p<P;p++){g.a.push_back(rng()%K);g.b.push_back(rng()%K);g.u.push_back(U()*.7);}return g;}
G mut(G g,D s,bool st){D t=0;for(auto&x:g.m){x*=exp(s*N());x=max(x,1e-3);t+=x;}for(auto&x:g.m)x/=t;for(auto&x:g.u)x=min(1.,max(0.,x+s*.4*N()));
  if(st&&U()<.3){int p=rng()%P;if(U()<.5)g.a[p]=rng()%K;else g.b[p]=rng()%K;} if(st&&U()<.1){int p=rng()%P,q=rng()%P;swap(g.a[p],g.a[q]);swap(g.b[p],g.b[q]);swap(g.u[p],g.u[q]);}return g;}
int main(int c,char**v){K=atoi(v[1]);P=atoi(v[2]);BT=atof(v[3]);rng.seed(atoi(v[4]));D tl=atof(v[5]);CM=c>6?atof(v[6]):0; // mmin: exclude near-stars: penalise small mass of played pair
  auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<D>(chrono::steady_clock::now()-t0).count();};
  vector<pair<D,G>> top;long ev=0;
  while(el()<tl){G g=rnd();R r=sim(g,60);D f=r.v;D s=.5;int fail=0;while(s>.004&&el()<tl){G h=mut(g,s,s>.05);R q=sim(h,60);ev++;
      if(q.v>=f){if(q.v>f+1e-7)fail=0;f=q.v;g=h;}else fail++; if(fail>150){s*=.6;fail=0;}}
    R q=sim(g,2000);top.push_back({q.v,g});}
  sort(top.begin(),top.end(),[](auto&a,auto&b){return a.first>b.first;});
  printf("K %d P %d BT %.3f evals %ld runs %zu best:",K,P,BT,ev,top.size());for(int i=0;i<(int)min<size_t>(8,top.size());i++)printf(" %.5f",top[i].first);puts("");
  for(int z=0;z<1&&z<(int)top.size();z++){G&g=top[z].second;R r=sim(g,4000,true);printf("v %.6f final play (%d,%d) levels %.3f %.3f T %.3f %.3f m:",r.v,g.a[r.ph],g.b[r.ph],r.x,r.y,r.ta,r.tb);for(D x:g.m)printf(" %.4f",x);puts("");}
}
