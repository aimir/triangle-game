#include "sim_t.h"
int main(int c,char**a){AP=atof(a[2]);D a0=atof(a[1]);V m={.63073,.00502,.18311,.18114};Sim M(2.0005,m,1,a0);D h=.0005;
 auto go=[&](int i,int j,D l,bool pr){int n=l/h;for(int r=0;r<n;r++){Sim B=M;if(!M.play(i,j,l/n))break;if(pr&&r%130==0){V q,f;D bd=B.split(1,q,f);D tg=1-B.b/2*(2*B.X[1]-B.X[1]*B.X[1]);
   printf("X1 %.3f nu1 %.3f nu0 %.3f Y-tgt %+.4f d(Y-tgt)/dX %+.4f U %.3f A %.3f bd %.2f missing %.4f |",B.X[1],B.nu[1],B.nu[0],B.Y(1)-tg,((M.Y(1)-(1-M.b/2*(2*M.X[1]-M.X[1]*M.X[1])))-(B.Y(1)-tg))/(M.X[1]-B.X[1]),B.U(1),Ares(a0,B.X[1]),bd,(M.def-B.def)/(l/n)/m[1]);
   for(int w=0;w<4;w++)printf(" %d: om %.3f def %.2f f %.2f",w,m[w]*B.W[1][w],1-q[w],f[w]);puts("");}}};
 go(2,0,.84,0);go(2,0,.782,0);go(2,0,.011,0);printf("host level: X2 %.3f nu2 %.3f\n",M.X[2],M.nu[2]);go(1,0,.897,1);go(1,0,.006,0);}
