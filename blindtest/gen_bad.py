import sys
# groups 0 i, 1 B, 2 L, 3 P, 4 J, 5 Q, 6 F ; target: B closed to Q, i open to B and Q, (i,B) tight, J open to i and B with partners in Q; then i x J
def plan(i=.0003,B=.2,L=.002,P=.1,J=.004,Q=.2,s0=.4,bp=.2,x=.8,bq=0.,qq=0.,ff=0.,pq=0.,order="BP,iL,BQ,JQ,FF",end=.3,n=1):
    m=[i,B,L,P,J,Q];m.append(1-sum(m));G=dict(i=1,B=2,L=4,P=8,J=16,Q=32,F=64);amt=dict(iL=s0,BP=bp,JQ=x,BQ=bq,QQ=qq,FF=ff,PQ=pq)
    ms=lambda X:sum(m[k] for k in range(7) if X>>k&1);out=[]
    pl=lambda X,Y,s:s>0 and out.append("%x %x %.8g"%(X,Y,s/max(ms(X),ms(Y))))
    n=int(n)
    for _ in range(n):
        for o in order.split(","): pl(G[o[0]],G[o[1]],amt[o]/n)
    pl(1,16,end)
    return "7 "+" ".join("%.8g"%z for z in m)+"\n"+"\n".join(out)
kw={}
for a in sys.argv[1:]:
    q,v=a.split("=");kw[q]=v if q=="order" else float(v)
print(plan(**kw))
