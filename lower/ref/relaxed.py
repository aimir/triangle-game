# The strongest Breaker that the proof of the star lemma allows: the waste of turn j is ANY number up to (A+G_j)/L_j
# (as if all claimed pairs were always between R_j and N_j and spread evenly). Free claims off the centre: g_tot of them, made as early
# as possible after L falls below l0. Smallest slack with which Maker still wins, compared with Gamma = 10 A^(2/3).
import sys
def play(q,d0,A,s,gt,l0):
    d=d0; L=(q+1-d)*(q+2-d)//2+s; G=0; W=0
    while True:
        if L<=0: return False
        w=min(d,(A+G)//L); thr=d-w
        if thr>q: return True
        W+=w; fr=q-thr; g=0
        if L<=l0 and G<gt: g=min(fr,gt-G)
        G+=g; L-=1+fr-g; d+=1
def slack(q,d0,A,gt,l0):
    lo,hi=0,int(30*A**(2/3))+10
    while lo<hi:
        m=(lo+hi)//2
        if play(q,d0,A,m,gt,l0): hi=m
        else: lo=m+1
    return lo
for q,d0,A in ((150,8,150),(150,8,1200),(300,9,2700),(300,2,300),(300,2,100000),(500,9,4500),(500,9,10**6)):
    G=10*A**(2/3); b=(0,)
    for gt in (0,10,25,50,100,200,400,1000,3000):
        for l0 in ([0] if gt==0 else [int(A**(2/3)*c) for c in (.3,1,3,10,30,100)]):
            x=slack(q,d0,A,gt,l0); b=max(b,(x,gt,l0))
    x0=slack(q,d0,A,0,0)
    print("q=%d d0=%d A=%d: Gamma=%.0f, slack without free claims %d (%.3f Gamma), best with free claims %d (%.3f Gamma, g=%d from L<=%d)"%(q,d0,A,G,x0,x0/G,b[0],b[0]/G,b[1],b[2]),flush=True)
