from replan import *
m=np.array([.467,.18,.232,.109,.012]);v=np.array([.0287,.01,.015]);pl=[(4,4),(1,1),(1,0),(2,1)];K=5;ph=[[(a,b,q)] for q,(a,b) in enumerate(pl)]
for N in (1,2,3,4):
  for mul in (1,2,4) if N<3 else (1,2):
    p=ph[:N];out=[]
    for r in (1.03,1.07,1.12):
        u=np.r_[r*m[4]**2/4,v[:N-1]];B=build(K,p,m,u,2.,1,mul=mul,Tmax=60)
        z=B.solve(m,u,2.,starts=(0,1,2))[0];cuts=sorted((round(float(B.cut(t,a,b).solve(m,u,2.,starts=(0,1,2))[0]),2),t,a) for t in range(B.t1+1,B.T) for a,b in {(int(x),int(y)) for x,y,q in zip(B.pa,B.pb,B.pt) if q==t})
        out.append((r,round(float(z),2),cuts[:2],B.t1,B.T))
    print('phases',N,'mul',mul,out,flush=True)
