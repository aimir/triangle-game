# Constants of lower2.tex. (1) sum of min(1,2B/(u+1/2)^2); (2) the final inequality of the star lemma; (3) the first step (Theorem 2);
# (4) the parameters of one round; (5) the parameters of many rounds.
import math, random
from fractions import Fraction as F
random.seed(1); ok=True
def chk(n,c):
    global ok; ok&=bool(c); print(("ok   " if c else "FAIL ")+n)
def s1(B): return 2*sum(min(1,2*B/(u+.5)**2) for u in range(200000))+2*2*B/199999
chk("(1) sum min(1,2B/(u+1/2)^2) <= 2+6 sqrt B",all(s1(B)<=2+6*math.sqrt(B) for B in (0,.1,1,2,7,30,1000,10**5,10**7)))
def half(A0,A1,B,G):
    Ga=4000+60*A0**.5+16*A1**(2/3)+36*B**.5
    L=30*A1/Ga**.5+30*G**.5+1800*A0/Ga+1800*(G/Ga)**.5+6+18*B**.5
    return L<=(Ga+G)/2
chk("(2) W <= (Gamma+G)/2",all(half(*[random.choice((0,10**random.uniform(0,12))) for _ in range(4)]) for _ in range(300000)))
def thm2(q):
    k=math.ceil(4*q**.5); need=[]
    for psi,A0,A1,B in ((1.5*q-k-10*q**.5-2,6*q,2*q,k*q+4*q),(1.5*q,6*q,3*q,0)):
        Ga=4000+60*A0**.5+16*A1**(2/3)+36*B**.5
        need.append(q*q/2+1.5*q+2-psi+2*k+2+Ga)
    return max(need)<=q*q/2+100*q**.75 and 2*(q+1)*(2*k+1)<q*q/2 and .75*k*.75*k>2.5*q and k+10*q**.5+q<=2*q
chk("(3) first step, q from 1e6 to 1e40",all(thm2(10**(6+i/20)) for i in range(0,680)))
def one(g,a,om,eps,A,D):
    z=min(om,eps)/(64*g); q=10**9*(A+D)*g**4/z**5; k=math.ceil(z*q); M=math.floor(z*z*q/(8*g)); D1=D+g+1
    c=[k+g*M<=eps*q, 2*((A+1)*q+g*M*q)/(z*q)+(g+1)*M<z*q, k-(2*((A+1)*q+g*M*q)/(z*q)+M)>0, k-1+z*q+2*g*M<=3*z*q, 1+z*q+2*g*M<=3*z*q,
       .75*om-7*g*z>=om/4, g-a+3/8-1/8-7*g*z>=om/4, 2*g*M*(4*g*M)/q<=2*g*M*z, om/4-(g+1)*z>=om/8, M*om/(8*g*D1)>=z*z*om*q/(100*g*g*D1), om-2*z>0]
    return all(c)
chk("(4) one round",all(one(math.floor(a)+1,a,random.uniform(1e-4,.5),10**random.uniform(-5,-.01),random.uniform(1,20),random.randint(1,99)) for a in (random.uniform(.5,12) for _ in range(20000))))
def many(g,i,om,eps):
    ci=F(1,g*4**i); r=ci*om/2; N=math.ceil(1/r); eta=F(1,2**(i+3)); tau=min(ci*om/4,eta); e1=min(eps/N,tau*om/(16*N))
    return N*r>=1 and 2*N*e1<=om/8 and 2*N*e1/tau<=om/8 and N*e1<=eps and 1-F(1,8)-F(1,4)>F(1,2) and ci/2-ci/4>=ci/4 and F(1,2**(i+2))==2*eta
chk("(5) many rounds",all(many(g,random.randint(1,g),F(random.randint(1,500),1000),F(random.randint(1,999),1000)) for g in (random.randint(1,9) for _ in range(5000))))
print("ALL OK" if ok else "SOMETHING FAILED")
