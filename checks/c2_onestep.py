# Check 2a: one-step supermartingale inequality, exact rationals; also necessity of the hypothesis sigma'(1-1/m)<=sigma
from fractions import Fraction as F
cnt=viol=ctrl=0; tight=None
thetas=[F(1,1000),F(1,10),F(1,2),F(1),F(3),F(54),F(1000)]
grid=[F(i,20) for i in range(1,60)]   # rho/nu
for th in thetas:
    for m in range(1,17):
        for j in range(0,m+1):
            for t in grid:
                s=min(F(1),t)
                if m==1:
                    cnt+=1
                    if 1>(1+s*th)**j: viol+=1
                    continue
                smax=min(F(1),t/(1-F(1,m)))
                for s2 in {smax,s,(smax+s)/2}:       # s2=smax is the true update
                    z=s2*th/(1+s2*th)
                    # direct expectation, not the formula from the paper
                    direct=F(j,m)*(1+s2*th)**(j-1 if j else 0)+(1-F(j,m))*(1+s2*th)**j
                    a=(1+s2*th)**j*(1-F(j,m)*z); b=(1+s2*th)**j*(1-z/m)**j
                    c=(1+s2*th*(1-F(1,m)))**j; d=(1+s*th)**j
                    cnt+=1
                    if not(direct==a and a<=b and b==c and c<=d and 0<=z<1): viol+=1
                    if j and s<1:
                        r=float(a/d)
                        if tight is None or r>tight[0]: tight=(r,m,j,float(s),float(th))
                # control: overshoot sigma' by 10% must break it for some cases
                s3=min(F(1),smax*F(11,10)); z=s3*th/(1+s3*th)
                if (1+s3*th)**j*(1-F(j,m)*z)>(1+s*th)**j: ctrl+=1
print("cases",cnt,"violations",viol,"max ratio E[Z']/Z",tight,"| control (sigma' 10%% too large) violations %d"%ctrl)
