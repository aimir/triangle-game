// two centres in alternating blocks against the class-uniform rule; leaves are assumed fresh, threats = degree (round-0 noise ignored)
#include <bits/stdc++.h>
using namespace std;int main(int c,char**v){double beta=atof(v[1]);long n=atol(v[2]);double eps=atof(v[3]);long q=ceil(sqrt(beta*n)),m=max(2L,(long)(eps*q));mt19937_64 g(1);
 double U1=n-2,U2=n-2;long d1=0,d2=0;bool a2=true;for(long s=0;;s++){for(int i=0;i<m;i++){if(U1<n*.002||d1>q){goto e;}long f=max(0L,q-d1);U1--;d1++;for(long k=0;k<f;k++){if(s==0)continue;if(a2&&U2>0&&(g()&1))U2--;else if(U1>0)U1--;}}
  if(a2)for(int i=0;i<m;i++){if(U2<n*.002){a2=false;break;}long f=max(0L,q-d2);U2--;d2++;if(s)U2=max(0.,U2-f);}}
 e:printf("beta %.3f n %ld mesh %.4f: d1/q %.3f open share left at u1 %.3f, d2/q %.3f %s\n",beta,n,(double)m/q,(double)d1/q,U1/n,(double)d2/q,d1>q?"MAKER WINS":"u1 closed");}
