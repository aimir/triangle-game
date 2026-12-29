import sys,time
from round_sim import *
def setup(q,a,sizes,A,seed,D=3,cap=None):
    B=Board(q,cap or sum(sizes)+6000,A,seed); B.mode="hub"; B.x=-1; B.isleaf=np.zeros(len(B.c),bool); Ws=[]
    for m in sizes:
        W=B.new(m); B.d[W]=D; B.c[W]=np.round((D-a)*q); Ws.append(W)
    return B,Ws
q=int(sys.argv[1]); t0=time.time()
kinds=[("close",0),("close",1),("closeall",0),("closeall",10),("split",0),("greedy",0),("greedy",1),("atw",0),("closelast",0),("olds",0),("rand",.5)]
for a in (0.75,1.0,1.75,2.0,2.5):
    g=int(a)+1; b=a+.25
    for kind,pre in kinds:
        B,Ws=setup(q,a,[q//4]*g,3.0,1,cap=g*(q//4)+200); k,M=100,10
        r,cl,t,info=rnd(B,Ws,[a]*g,b,k,M,.05,Breaker(kind,pre))
        if r!="OK": print("a=%.2f %-9s pre=%g: %s after %d turns of the hub phase"%(a,kind,pre,r,t),flush=True); continue
        print("a=%.2f %-9s pre=%g: types %s mean E at the end %.3f, beta=%.1f, classes with E>=0: %s, hub Psi/q=%.2f"%(a,kind,pre,info["types"],info["sumE"],info["beta"],[len(c) for c in cl],info["hubpsi"]),flush=True)
print("all assertions passed; %.0f s"%(time.time()-t0))
