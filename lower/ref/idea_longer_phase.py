# IDEA, not a result: a first phase with about 4 sqrt(q) turns instead of log q.
# Psi(v) = q d(v) - c(v) - d(v)^2/2 is what counts for the star at v: up to small terms Maker wins if n-1 >= (q^2+3q)/2 - Psi(v).
# lower.tex reaches Psi = q. Plan: (A) k turns x1-y for new y (set Y1); (B) choose y1 in Y1 with few claims, k turns y1-y' for new y' (set Y2);
# (C) play an open pair y y' between Y1 and Y2. In (A), (B) Breaker must pay almost everything at the centre, otherwise Psi(centre) grows.
# So he can close at most about q of the k^2 = 4q pairs between Y1 and Y2, and in (C) two vertices with Psi = 2q share only q new claims.
# Breaker here: shares eA, eB of his free claims are used off the centre (eA: spread on Y1; eB: closing pairs Y1 x Y2, evenly or on few vertices).
import math,sys
import numpy as np
def run(q,k,eA,eB,mode):
    T=math.ceil(math.log2(q)); psi=lambda d,c:q*d-c-d*d/2
    d1=T; c1=q*(T-1)+1.0                                  # x1 after the first log q turns
    c=np.zeros(k)                                         # claims at Y1
    for i in range(k):
        free=q-d1; ex=eA*free
        c[i]+=d1; c[:i]+=1                                # threats: y_i with all neighbours of x1
        c[:i+1]+=ex/(i+1); c1+=free-ex; d1+=1
    A=psi(d1,c1)/q
    b=int(np.argmin(c)); cb=c[b]; db=1; Y1=np.delete(c,b); m=k-1
    closed=np.zeros((m,k),bool); c2=np.zeros(k); ptr=0
    for j in range(k):
        free=q-db; ex=int(eB*free); c2[j]+=db; c2[:j]+=1  # threats y'_j with neighbours of y1 (x1 and older y')
        cl=0
        while cl<ex:                                      # close pairs with Y2 so far
            if mode==0:                                   # evenly: all pairs of the newest vertices first
                f=np.flatnonzero(~closed[:,:j+1].all(axis=0))
                if len(f)==0: break
                col=f[-1]; rows=np.flatnonzero(~closed[:,col])[:ex-cl]
                closed[rows,col]=True; Y1[rows]+=1; c2[col]+=len(rows); cl+=len(rows)
            else:                                         # few vertices of Y1 first
                f=np.flatnonzero(~closed[:,:j+1].all(axis=1))
                if len(f)==0: break
                r=f[0]; cols=np.flatnonzero(~closed[r,:j+1])[:ex-cl]
                closed[r,cols]=True; Y1[r]+=len(cols); c2[cols]+=1; cl+=len(cols)
        cb+=free-cl; db+=1
    B=psi(db,cb)/q
    tot=(2*q*2-4)-(Y1[:,None]+c2[None,:]); tot[closed]=-1e18
    C=(tot.max()-q)/2/q                                   # Breaker shares q claims between the two ends
    return max(A,B,C),A,B,C,closed.mean()
for q in map(int,sys.argv[1:] or (400,2500,10000)):
    k=int(2*math.sqrt(q)); best=None
    for eA in (0,.002,.005,.01,.02,.05):
        for eB in (0,.002,.005,.01,.02,.05,.1):
            for mode in (0,1):
                r=run(q,k,eA,eB,mode)
                if best is None or r[0]<best[0][0]: best=(r,eA,eB,mode)
    r,eA,eB,mode=best
    print("q=%6d k=%3d: worst Psi/q for Maker = %.3f (x1 %.2f, y1 %.2f, pair %.2f; closed share %.2f; eA=%.3f eB=%.3f mode %d); (1.5-Psi/q)*sqrt q = %.2f"%(q,k,r[0],r[1],r[2],r[3],r[4],eA,eB,mode,(1.5-r[0])*math.sqrt(q)),flush=True)
# Loss in the final star: one old neighbour of the centre has up to B=(k+T)q claims, so near the end every play may have waste 1;
# besides, Maker avoids the at most 2k+T+2 vertices touched before. (Gain over the star)/q = Psi/q - loss/q; lower.tex has less than 1.
def star_slack(q,B,w):
    def win(s):
        d=2; L=(q-1)*q//2+s
        while L>0:
            ww=w if L<=B else 0
            if d-ww>q: return True
            L-=1+q-d+ww; d+=1
        return False
    lo,hi=0,20*q
    while lo<hi:
        m=(lo+hi)//2
        if win(m): hi=m
        else: lo=m+1
    return lo
print("loss of the final star, and net gain if Psi = 1.5q - 2.4 sqrt q:")
for q in (400,2500,10000,10**5,10**6):
    k=int(2*math.sqrt(q)); T=math.ceil(math.log2(q)); l=star_slack(q,(k+T)*q,1)+2*k+T+2
    print("   q=%7d loss %6d = %.3f q = %.2f q^(3/4);  net gain %.2f q"%(q,l,l/q,l/q**.75,1.5-2.4/math.sqrt(q)-l/q))
