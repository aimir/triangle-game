import sys
# Aims at the position of greedy.tex, Theorem "bad", from the empty board. B is separated from Q by FORCED claims: tiny R has stars into Q, then B x R.
# groups 0 i, 1 B, 2 R, 3 Q, 4 J, 5 F ; last play i x J ; J has positive mass, so that cutting i-J is not free
def plan(i=.0005,B=.15,R=.004,Q=.1,J=.03,xR=.6,t=.12,x=.5,s0=.3,order="RQ,BR,JQ,iF",end=.4,n=1):
    m=[i,B,R,Q,J];m.append(1-sum(m));G=dict(i=1,B=2,R=4,Q=8,J=16,F=32);amt=dict(RQ=xR,BR=t,JQ=x,iF=s0)
    ms=lambda X:sum(m[k] for k in range(6) if X>>k&1);out=[]
    # level of the play as seen by the FIRST named set
    pl=lambda X,Y,s:s>0 and out.append("%x %x %.8g"%(X,Y,s/ms(Y)))
    for _ in range(int(n)):
        for o in order.split(","): pl(G[o[0]],G[o[1]],amt[o]/int(n))
    pl(1,16,end)
    return "6 "+" ".join("%.8g"%z for z in m)+"\n"+"\n".join(out)
if __name__=="__main__":
    kw={}
    for a in sys.argv[1:]:
        q,v=a.split("=");kw[q]=v if q=="order" else float(v)
    print(plan(**kw))
