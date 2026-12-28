import sys
def plan(m1=.35,r=2,K=.004,b=.002,a=.0005,xc=.06,y=.35,n=8,sj=.01,xK=.6,aK=.08,tail=1,mR=0.,inK=1,kf=1):
    r=int(r);n=int(n)
    rest=1-m1-r*K-a-b-mR
    m=[m1]+[rest/r]*r+[K]*r+[b,a]+([mR] if mR>0 else [])
    J1=1;J=[2<<i for i in range(r)];Q=[(2<<r)<<i for i in range(r)];B=1<<(1+2*r);A=2<<(1+2*r);R=(4<<(1+2*r)) if mR>0 else 0
    ms=lambda X:sum(m[i] for i in range(len(m)) if X>>i&1)
    P=[]
    pl=lambda X,Y,s:P.append("%x %x %.8g"%(X,Y,s/max(ms(X),ms(Y))))
    Ks=sum(Q);J2=sum(J)
    pl(J1|(Ks if inK else 0),J1|(Ks if inK else 0),xc)
    if kf:
        for i in range(r): pl(Q[i],J[i],xK)
    for i in range(n): pl(J2|R,J2|R,sj/n); pl(B,J1,y/n)
    if not kf:
        for i in range(r): pl(Q[i],J[i],xK)
    for i in range(r): pl(A,Q[i],aK)
    if tail: pl(A,J1,9)
    return "%d "%len(m)+" ".join("%.8g"%x for x in m)+"\n"+"\n".join(P)
kw={}
for s in sys.argv[1:]:
    q,v=s.split("="); kw[q]=float(v)
print(plan(**kw))
