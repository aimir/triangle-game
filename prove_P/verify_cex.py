# Checks the counterexamples to (P) of P_false.tex with an independent RK4 integrator (model.py) and with the closed formulas.
from model import *
import math
print("== Theorem 1: eps=1/1000, eta=12 eps, p=2 eta eps+2 eps^2")
eps=1e-3;eta=12*eps;p=2*eta*eps+2*eps**2;rho=1-2*p;d=(1-eta)/rho;w=math.exp(-2*rho*d*d);a=math.exp(-2*d*eps)
u=1-4*eps+2*w*eps**2+rho*(1-a)**2;pW=p-2*eps+w*eps**2+rho*(1-a)
print(" closed form (masses of j,k -> 0): u-(1-2eps)^2 = %.4e   (P)-1 = S+sqrt(u)-1 = %.4e   W_jA = %.4f"%(u-(1-2*eps)**2,2*eps+math.sqrt(u)-1,pW/p))
for n in (1000,4000):
    t=1e-15;M=Model([1-2*p-2*t,p,p,t,t]);R,A,B,j,k=range(5);dd=(1-eta)/M.m[R]
    r=[M.play(A,R,dd,n)/dd,M.play(B,R,dd,n)/dd,M.play(j,A,eps/p,n)*p/eps,M.play(k,B,eps/p,n)*p/eps]
    v=M.P(j,k);S=M.S(j,k)
    print(" RK4 n=%d played fractions %s maxS %.4f minW %.2e W_AR %.3e W_BR %.3e W_jA %.4f W_jk %.6f | (P)-1 = %.4e, S+sqrt(u)-1 = %.4e"%(n,np.round(r,6),M.maxS,M.W.min(),M.W[A,R],M.W[B,R],M.W[j,A],M.W[j,k],v[0]-1,S+math.sqrt(v[3])-1))
print("== Larger violation (found by search): types R1,R2,A,j,k")
def big(n,t=1e-12):
    M=Model([.3792,1-.3792-1.445e-4-2*t,1.445e-4,t,t]);R1,R2,A,j,k=range(5);m=M.m
    M.play(A,R1,.21204/m[R1],n);M.play(k,R2,.38410/m[R2],n);M.play(k,R1,.39733/m[R1],n);M.play(A,R2,.77210/m[R2],n);M.play(j,A,.003690/m[A],n)
    return M,M.P(j,k),j,k
for n in (500,2000,8000):
    M,v,j,k=big(n);print(" n=%d (P)-1 = %.6e  T_j(k) %.5e x_k %.5f u %.5f W_jk %.6f maxS %.5f min W %.2e x %s"%(n,v[0]-1,v[1],v[2],v[3],M.W[j,k],M.maxS,M.W.min(),np.round(M.x(),6)))
print("== Theorem 2: sequential stars, N blocks, ((P)-1)/(T_j(k) x_k) from the closed formula, against 2X-2+w")
for eta,N in ((.05,200),(.01,400),(.001,800)):
    # geometric blocks of 1-v from 1 to eta^2; block density from (1-x)^2=1-v, times (1-1e-6)
    g=np.exp(np.linspace(0,2*math.log(eta),N+1));rh=g[:-1]-g[1:];x=1-np.sqrt(g);di=(x[1:]-x[:-1])/rh*(1-1e-6)
    X=(rh*di**2).sum();w=math.exp(-2*X)
    for eps in (eta/100,eta/10000):
        a=np.exp(-2*di*eps);u=1-4*eps+2*w*eps**2+(rh*(1-a)**2).sum()   # p-> 0 limit
        ex=((u-(1-2*eps)**2)/(1-2*eps+math.sqrt(u)))/eps**2
        print(" eta %.3f N %d eps %.1e: ratio %.4f   predicted limit 2X-2+w = %.4f"%(eta,N,eps,ex,2*X-2+w))
