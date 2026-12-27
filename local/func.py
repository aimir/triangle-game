# Functional form of the dual bound with W' = kappa/b, cap W*.  Scale zeta+Y=1.  unknown: b(W) nonincreasing, z(W)>=0 nonincreasing, om=0.
# J >= 2(1-v*) zeta Y-(2v*-1) zeta^2 + int_0^{We} { (b/kap)[2 v* z -2 b (v-v*)] - v b^2 W + 2 v M } dW ;  du = b/kap dW
import casadi as ca,numpy as np,sys
def solve(Y,kap,N=24,full=True,tries=6,seed=0,om_on=False,bmax=30):
    zeta=1-Y;Ws=min(np.log(2),2*zeta);vs=np.exp(-Ws);rng=np.random.default_rng(seed);out=[]
    o=ca.Opti();b=o.variable(N);z=o.variable(N);om=o.variable(N);We=Ws if full else o.variable()
    if not full: o.subject_to(o.bounded(1e-4,We,Ws))
    h=We/N;J=2*(1-vs)*zeta*Y-(2*vs-1)*zeta**2;u=0;Us=[]
    o.subject_to(o.bounded(1e-3,b,bmax));o.subject_to(z>=0);o.subject_to(om>=0);o.subject_to(om<=z)
    if not om_on: o.subject_to(om<=1e-9)
    for i in range(N-1): o.subject_to(b[i]>=b[i+1]);o.subject_to(z[i]>=z[i+1])
    for i in range(N):
        W=(i+.5)*h;v=ca.exp(-W);um=u+h*b[i]/kap/2;M=0;K=0
        for j in range(i): M=M+h*b[j]/kap*(b[j]-ca.sqrt(b[j]**2-b[i]**2+1e-9));K=K+h*b[j]/kap*(z[j]-z[i]-om[j])
        M=M+h/2*b[i]**2/kap
        o.subject_to((1-um+z[i])**2-2*K>=b[i]**2*ca.exp(-2*M/b[i]**2))
        J=J+h*(b[i]/kap*(2*vs*z[i]+2*(1-vs)*om[i]-2*b[i]*(v-vs))-v*b[i]**2*W+2*v*M);u=u+h*b[i]/kap
    if full: o.subject_to(u<=Y)
    else: o.subject_to(u==Y)
    o.minimize(J);o.solver('ipopt',{'print_time':0,'ipopt.print_level':0,'ipopt.sb':'yes','ipopt.max_iter':500,'ipopt.max_cpu_time':12.})
    for t in range(tries):
        b0=1+rng.choice([.1,1,4])*np.sort(rng.random(N)**rng.choice([1,3]))[::-1]
        o.set_initial(b,b0);o.set_initial(z,np.maximum(b0-1,0)+.1)
        if not full: o.set_initial(We,Ws*rng.uniform(.1,.9))
        try: s=o.solve();out.append((float(s.value(J)),s.value(b),s.value(z),s.value(u),s.value(We) if not full else Ws,s.value(om)))
        except Exception: pass
    out.sort(key=lambda r:r[0]);return out
if __name__=='__main__':
    kap=float(sys.argv[1]);np.set_printoptions(precision=3,suppress=True,linewidth=200)
    for Yr in map(float,sys.argv[3:]):
        Y=Yr/(1+Yr)
        for full in (True,False):
            r=solve(Y,kap,N=int(sys.argv[2]),full=full,tries=4)
            if r: q=r[0];print('Y/zeta',Yr,'kap',kap,'cap' if full else 'nocap','J/zeta^2 %.4f J/Y^2 %.4f'%(q[0]*(1+Yr)**2,q[0]/Y**2),'We %.3f u %.3f/%.3f'%(q[4],q[3],Y),'b',q[1][::max(1,len(q[1])//6)],'z',q[2][::max(1,len(q[1])//6)],flush=True)
