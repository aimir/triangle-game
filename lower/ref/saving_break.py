# What happens to lower.tex when Breaker may save claims. Counts only (Maker always plays to vertices without waste, the best case for Maker).
# Maker: T turns of the first phase as in the lemma "Falling behind", then the star at the vertex x with the largest z = d-c/q.
import math
def game(n,q,T,save):
    d={0:1,1:1}; c={0:0.0,1:0.0}; bank=0; nxt=2
    def answer(x,y,forced):
        nonlocal bank
        free=bank+q-forced
        if save: bank=free                        # answers threats only, keeps the rest
        else:                                     # equalises z(x), z(y) as well as he can (the worst case of the lemma)
            zx,zy=d[x]-c[x]/q,d[y]-c[y]/q
            a=min(free,max(0,(free+(zx-zy)*q)/2)); c[x]+=a; c[y]+=free-a
    answer(0,1,0); x=0
    for t in range(2,T+1):
        x=max(d,key=lambda v:d[v]-c[v]/q); y=nxt; nxt+=1
        f=d[x]; d[y]=1; c[y]=float(f); d[x]+=1; answer(x,y,f)
    x=max(d,key=lambda v:d[v]-c[v]/q)
    z=d[x]-c[x]/q; L=n-1-d[x]-math.ceil(c[x]); D=d[x]; b0=bank
    while L>0:
        if D>q+bank: return True,z,b0
        free=q+bank-D; pay=min(free,L-1); bank=free-pay if save else 0; L-=1+pay; D+=1
    return False,z,b0
def least_n(q,T,save):
    lo,hi=3,q*q+10*q+50
    while lo<hi:
        m=(lo+hi)//2
        if game(m,q,T,save)[0]: hi=m
        else: lo=m+1
    return lo
print("least n with which Maker's plan wins; star = plan without first phase")
for q in (150,300,1000,3000):
    T=(q-1).bit_length(); s=(q+1)*(q+2)//2+2
    a,b=least_n(q,T,False),least_n(q,T,True)
    print("q=%5d T=%2d star %8d | no saving %8d (gain %.3f q) | saving %8d (gain %.3f q)"%(q,T,s,a,(s-a)/q,b,(s-b)/q))
q=500000; T=(q-1).bit_length(); n=1+math.ceil((q*q+q)/2+2+T*T/2+10*(T*q)**(2/3))
print("q=%d, n=%d = the smallest n allowed by the condition of the theorem:"%(q,n))
for sv in (False,True):
    r=game(n,q,T,sv); print("   saving" if sv else "   no saving","-> Maker's plan wins:",r[0],"  z(x) at the start of the star %.6f, saved claims %d = %.2f q"%(r[1],r[2],r[2]/q))
print("known threshold with saving at this n: ceil(sqrt(2n-2)-3/2) =",math.ceil(math.sqrt(2*n-2)-1.5),"<= q, so there Breaker wins and the theorem is false with saving.")
print("Conclusion of 'Falling behind' with saving: Breaker waits T-1 turns, then spreads Tq claims over the T+1 vertices of Maker's tree:")
for T in (1,2,3,5,9): print("   T=%d: all z = T/(T+1) = %.4f, the lemma says some z >= 1-2^-T = %.4f"%(T,T/(T+1),1-2**-T),"FAILS" if T/(T+1)<1-2**-T else "holds")
