#define main main_unused
#include "bar.cpp"
#undef main
int main(){K=5;P=4;MODE=57;G g;D ti=1e-5;D be=.25,et=.01;g.m={1-be-et-2*ti,be,et,ti,ti};g.a={2,2,3,4};g.b={0,1,1,2};g.u={1,1,1,.2};
 St s;for(int i=0;i<K;i++)for(int j=0;j<K;j++)s.d[i][j]=0,s.W[i][j]=1;const D*m=g.m.data();
 for(int p=0;p<P;p++){int i=g.a[p],j=g.b[p];D tot=g.u[p]/max(m[i],m[j]),done=0;int n=0;
  while(done<tot&&n<2000000){D S=Sij(s,m,i,j);if(s.W[i][j]<1e-6||S>=1)break;D h=min(tot-done,p==3?2e-3:1e-3);step(s,m,i,j,h);done+=h;n++;
   if(p==3&&n%200==0){D a=0,b=0,u=0,xk=0;for(int r=0;r<K;r++){a+=m[r]*s.d[4][r]*s.W[r][3];b+=m[r]*s.d[3][r]*s.W[r][4];u+=m[r]*s.W[r][3]*s.W[r][4];xk+=m[r]*s.d[3][r];}
    printf("a %.5f b %.5f sqrt(u) %.5f xk %.5f  P=%.6f  N=%.6f  S_jl %.4f W_jl %.4f\n",a,b,sqrt(u),xk,a+sqrt(u)+xk,a+b+sqrt(u),Sij(s,m,4,2),s.W[4][2]);}}
  printf("phase %d done: levels",p);for(int a=0;a<K;a++){D x=0;for(int k=0;k<K;k++)x+=m[k]*s.d[a][k];printf(" %.4f",x);}puts("");}
}
