// Numerical check of Theorem 1 (rule top) on random schedules that obey its hypothesis: at all times every type has level <= p or passive part <= eps.
// A play that would break the hypothesis is stopped there; the schedule goes on with the next play.
// Reported: largest S and S-bound; largest q_u-(1-a_u) and q_u R_u - D(a_u) over types with passive part <= eps. Theorem: all three differences <= 0 up to O(step).
// args: beta p eps seed runs h
#include "fast.h"
int main(int c,char**v){db be=atof(v[1]),p=atof(v[2]),ep=atof(v[3]);mt19937_64 E(atoi(v[4]));int N=atoi(v[5]);db h=atof(v[6]);auto U=[&]{return (E()>>11)*0x1p-53;};
 db z2=1-2/be,s2=z2-2*ep+ep*ep,s=sqrt(max(0.,s2)),bd=max(2*p,1-3*s/8);bool ok=s2>0&&s>=2*be*ep&&(1-2*p)*s>=be*ep&&ep<=.05&&be<=3;
 db A=-9,B=-9,C=-9,mxS=0,mxa=0,mxHH=0;long pl=0;
 for(int r=0;r<N;r++){Sim S;int K=3+E()%6;db m[KM],t=0,a[KM]={0},pp[KM]={0};for(int i=0;i<K;i++)t+=m[i]=U()<.5?U():pow(10,-6*U());for(int i=0;i<K;i++)m[i]/=t;S.init(K,be,m);S.rule=8;
  int n=4+E()%16;for(int q=0;q<n;q++){int i=E()%K,j=E()%K;db am=U()<.5?U()*.3:U();db dd=h/max(m[i],m[j]);int st=am/h;
   for(int w=0;w<st;w++){if(S.fb(i,j)<=0)break;int u=S.x[i]>=S.x[j]?i:j,o=u==i?j:i;db du=m[o]*dd,dv=m[u]*dd;
     if(i==j){db x=S.x[i]+du;if(x>p&&pp[i]+du/2>ep)break;}else{if(S.x[o]+dv>p&&pp[o]+dv>ep)break;if(S.x[u]+du>p&&pp[u]>ep)break;}
     pair<int,int>L[1]={{i,j}};if(!S.play1(L,1,dd))break;pl++;if(i==j)a[i]+=du/2,pp[i]+=du/2;else a[u]+=du,pp[o]+=dv;
     if(w%4==0)for(int x=0;x<K;x++){db Q=0,R=0;for(int y=0;y<K;y++){db f=S.fb(x,y);Q=max(Q,f);R+=m[y]*S.rho(x,y);if(f>0){db T=S.S(x,y);if(T>mxS)mxS=T;A=max(A,T-bd);if(a[x]>.5&&a[y]>.3)mxHH=max(mxHH,T);}}
       if(pp[x]<=ep&&Q>0){B=max(B,Q-(1-a[x]));C=max(C,Q*R-(1-be*((1-ep)*a[x]-a[x]*a[x]/2)));mxa=max(mxa,a[x]);}}}}}
 printf("beta %.3f p %.2f eps %.4f (hypothesis %s) h %.4f runs %d steps %ld: max S %.4f, S-bound %.4f, q-(1-a) %.5f, qR-D %.5f, largest a %.3f, max S with a_u>.5,a_v>.3: %.3f\n",be,p,ep,ok?"ok":"VIOLATED",h,N,pl,mxS,A,B,C,mxa,mxHH);}
