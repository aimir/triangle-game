# "Groups" attack against the exact typed rule with ANNOUNCED types (types 0: mass a, 2: mass 1-a, tiny type 1).
# Maker plays 0-2 up to level x0 at type 0 so that no vertex of type 2 has two neighbours in one group of type 0 (groups have A q vertices).
# Then two vertices of a group never have a common neighbour, and forced claims never close a pair inside a group.
# A vertex v of type 1 is raised to level t inside one group, w is another vertex of that group: S(v,w) = t + x0.
# Free claims at v are uniform over type 0 (rate beta(1-x0-t)), so the group must have A = int_0^t ds/F(s), F = 1 - beta((1-x0)t - t^2/2)/a.
# Counting: A <= (1-a)/(beta x0).
import numpy as np,sys
for beta in (2.0,2.02,2.05,2.1,2.2,2.3):
    best=(0,)
    for a in np.linspace(.02,.98,97):
        for x0 in np.linspace(.005,.6,120):
            if x0*a/(1-a)>.7: continue
            t=np.linspace(0,1-x0,2001); F=1-beta*((1-x0)*t-t*t/2)/a
            ok=F>1e-4; k=len(t) if ok.all() else np.argmin(ok)
            A=np.concatenate([[0],np.cumsum((1/F[1:k]+1/F[:k-1])/2)*(t[1]-t[0])])
            j=np.searchsorted(A,(1-a)/(beta*x0))-1
            if j>0 and t[j]+x0>best[0]: best=(t[j]+x0,a,x0,t[j],A[j])
    print('beta %.2f star %.3f  best S %.3f  a %.2f x0 %.3f t %.3f A %.2f'%((beta,1-np.sqrt(max(0,1-2/beta)))+best))
