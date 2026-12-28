# Plan of Proposition "noblock" in the first version LL_0 of the model (one label, no blocked pairs).
# Breaker spends the whole budget; share al1 at cell 1 in phase (1), share al2 at cell 1 in phase (2) (constant shares on a grid).
# Maker attacks the cell with the smaller claims. Printed: over all shares, the smallest value of F at the moment when S>1 is reached.
import math
def play(beta,al1,al2,z=.2,L=10**6,tau=1e-3,steps=2000):
    a=[1.,1.]; C=[0.,0.]
    for _ in range(steps):
        f=beta*z/steps                      # S_12=0
        for i,sh in ((0,al1),(1,1-al1)): C[i]+=f*sh; a[i]*=math.exp(-f*sh/(a[i]+tau))
    if C[0]>C[1]: a.reverse()
    y=0; h=1/math.sqrt(L); n=0
    while True:
        S=z*a[1]+y
        if S>1: return a[0],y
        f=beta*(1-S)*h; w2=a[1]*(1-n/L)     # leaves of cell 1 may be closed for cell 2
        a[0]*=math.exp(-f*al2/(a[0]+tau)); a[1]*=math.exp(-f*(1-al2)/(w2+tau)); y+=h; n+=1
for beta in (2.0,2.1,2.15,2.3,2.6):
    r=min((play(beta,i/20,j/20)[0],i/20,j/20) for i in range(21) for j in range(21))
    print(f"beta {beta}: smallest F_1k at the end {r[0]:.2e} (shares {r[1]}, {r[2]});  playable for Lambda=10 iff F >= {1e-3*math.exp(-10):.1e}",flush=True)
