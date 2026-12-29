# Lemma "many" with practical constants: start with ONE set of leaves of lead a (g=floor(a)+1), nested sets as in the proof.
# After every round Maker keeps the class (I) or (II) of the proof and uses the smallest real lead in it as the new number lambda.
import sys,time
from round_sim import *
q=int(sys.argv[1]); a=float(sys.argv[2]); size=int(sys.argv[3]); M0=int(sys.argv[4]); kinds=sys.argv[5].split(",")
g=int(a)+1; b=a+.25
class Out(Exception): pass
def best(B,O):                                      # keep the better half if this helps: any subset is allowed
    O=np.array(O); return O
def many(i,Ws,ell,ctx):
    B,br=ctx["B"],ctx["br"]
    if i==1:
        M=min(M0,len(Ws[0])); ctx["rounds"]+=1
        if B.n+M+30>len(B.c) or time.time()-ctx["t"]>ctx["lim"]: raise Out("budget")
        r,cl,t,info=rnd(B,Ws,ell,b,M+20,M,.1,br)
        if r!="OK": raise Out(r)
        j=max(range(len(cl)),key=lambda c:(len(cl[c])>=max(2,M//4))*(10*(c==len(cl)-1))+len(cl[c])/1000)
        if not cl[j]: raise Out("empty")
        ctx["type"]=[x+y for x,y in zip(ctx["type"],info["types"])]
        return ("I" if j==g-1 else j),np.array(cl[j])
    # sets Ws[0..], the numbering j in results is the global index: Ws[0] has index i-1
    B0=B.c.copy(); d0=B.d.copy(); W=Ws[0]; m=max(4,len(W)//8); U=W[np.argsort(-B.z(W))[:m]]; U0=U; lam=float(B.z(U).min())
    for s in range(400):
        if lam>=b: return "I",U
        new=[]; el=[]
        for S,l in zip(Ws,ell):
            S=S[~np.isin(S,U0)&(B.d[S]==d0[S])&(B.c[S]-B0[S]<=.1*q)]
            S=S[np.argsort(-B.z(S))][:max(4,len(S)*3//4)]; new.append(S); el.append(min(float(B.z(S).min()),b-1e-9))
        sz=[len(U)]+[len(S) for S in new]
        if min(sz)<2 or any(x>y for x,y in zip(sz,sz[1:])): raise Out("sizes "+str(sz))
        typ,O=many(i-1,[U]+new,[lam]+el,ctx)
        if typ=="I": return "I",O
        if typ==i-2: 
            U=O; lam=float(B.z(U).min()); ctx["steps"][i]+=1
        else: return typ,O
    raise Out("steps")
for kind in kinds:
    pre=0
    if ":" in kind: kind,pre=kind.split(":"); pre=float(pre)
    B=Board(q,size+12000,4.0,3); B.mode="hub"; B.x=-1; B.isleaf=np.zeros(len(B.c),bool)
    W=B.new(size); D=4; B.d[W]=D; B.c[W]=round((D-a)*q)
    ctx=dict(B=B,br=Breaker(kind,pre),rounds=0,type=[0]*(g+1),steps={i:0 for i in range(2,g+1)},t=time.time(),lim=float(sys.argv[6]) if len(sys.argv)>6 else 50)
    try:
        typ,O=many(g,[W],[a],ctx); z=B.z(O); res="lead >= %.3f on %d vertices (needed %.2f), max degree %d"%(z.min(),len(O),b,B.d[O].max())
    except Out as e: res="stopped: "+str(e)
    print("q=%d a=%.2f |W|=%.2fq %-9s pre=%g: %s; rounds %d, turns %.2fq, cycle types %s, steps %s"%(q,a,size/q,kind,pre,res,ctx["rounds"],B.turns/q,ctx["type"],ctx["steps"]),flush=True)
