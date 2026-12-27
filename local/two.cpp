#define main main_unused
#include "bar.cpp"
#undef main
// types 0=X 1=R 2=Y 3=k 4=j ; plays R-X (theta on R), k-Y, Y-R, j-R
int main(int c,char**v){double th=atof(v[1]),R=atof(v[2]),Y=atof(v[3]);double h0=c>4?atof(v[4]):1e-3;K=5;D ti=1e-6;D m[KM]={1-R-Y-2*ti,R,Y,ti,ti};St s;
 for(int i=0;i<K;i++)for(int j=0;j<K;j++)s.d[i][j]=0,s.W[i][j]=1;
 int pa[4]={1,3,2,4},pb[4]={0,2,1,1};double lim[4]={th,9,9,9};double bP=-9,bN=-9,ba=0,bb=0;
 for(int p=0;p<4;p++){int i=pa[p],j=pb[p];double lev=0;
  while(lev<lim[p]){D S=Sij(s,m,i,j);if(s.W[i][j]<1e-5||S>=1-1e-9)break;D h=min({h0/m[j],(lim[p]-lev)/m[j],.05*s.W[i][j]/(2*(1-S))+1e-7/m[j]*0+1e-6});step(s,m,i,j,h);lev+=h*m[j];
   if(p==3){D a=0,b=0,u=0,xk=0;for(int r=0;r<K;r++){a+=m[r]*s.d[4][r]*s.W[r][3];b+=m[r]*s.d[3][r]*s.W[r][4];u+=m[r]*s.W[r][3]*s.W[r][4];xk+=m[r]*s.d[3][r];}
     if(a+sqrt(u)+xk>bP){bP=a+sqrt(u)+xk;ba=a;bb=xk;}bN=max(bN,a+b+sqrt(u));}}
  printf("play %d-%d lev %.5f S %.4f W %.4f | ",i,j,lev,Sij(s,m,i,j),s.W[i][j]);}
 printf("\n th %.3f R %.4f Y %.4f : max P-1 = %.3e at a=%.4f b=%.4f ratio %.4f | max N-1 = %.3e\n",th,R,Y,bP-1,ba,bb,(bP-1)/(ba*bb),bN-1);}
