import sys
def plan(m1=.4,K=.003,b=.0005,a=.0005,xc=.15,y=.4,n=20,sj=.004,xK=9,aK=9,tail=True):
    m=[m1,1-m1-K-a-b,K,b,a]; J1,J2,k,B,A=1,2,4,8,16
    ms=lambda X:sum(m[i] for i in range(5) if X>>i&1)
    P=[]
    pl=lambda X,Y,s:P.append("%x %x %.8g"%(X,Y,s/max(ms(X),ms(Y))))
    pl(J1|k,J1|k,xc)
    for i in range(n): pl(B,J1,y/n); pl(J2,J2,sj/n)
    pl(k,J2,xK); pl(A,k,aK)
    if tail: pl(A,J1,9); pl(A,J2,9)
    return "5 "+" ".join("%.8g"%x for x in m)+"\n"+"\n".join(P)
kw={}
for s in sys.argv[1:]:
    q,v=s.split("="); kw[q]=float(v) if q!='n' else int(v)
print(plan(**kw))
