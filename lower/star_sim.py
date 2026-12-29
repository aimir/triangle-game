# Plays the strategy of lower.tex (first phase + star) against several Breaker heuristics and compares with the plain star.
# For each heuristic: the smallest n for which Maker's strategy wins. Bookkeeping only for what matters (pairs as sets).
import random,sys
def play(n,q,T,brk,rnd):
    adjM=[set() for _ in range(n)]; adjB=[set() for _ in range(n)]
    def claim(a,b):
        if b in adjB[a] or b in adjM[a] or a==b: return False
        adjB[a].add(b); adjB[b].add(a); return True
    touched=set()
    def turn(x,y,phase):
        """Maker plays xy; returns True if Maker wins"""
        if adjM[x]&adjM[y]: return True
        thr=[(y,v) for v in adjM[x] if v not in adjB[y]]+[(x,v) for v in adjM[y] if v not in adjB[x]]
        adjM[x].add(y); adjM[y].add(x); touched.update((x,y))
        if len(thr)>q: return True
        for a,b in thr: claim(a,b)
        k=q-len(thr); brk(n,q,k,x,y,adjM,adjB,claim,phase,rnd); return False
    x=0
    if T>0:
        turn(0,1,1); x=0 if len(adjB[0])<=len(adjB[1]) else 1; fresh=n-1
        for _ in range(T-1):
            while adjM[fresh] or adjB[fresh]: fresh-=1
            y=fresh
            if turn(x,y,1): return True
            z=lambda v:len(adjM[v])-len(adjB[v])/q
            if z(y)>z(x): x=y
    while True:
        R=[y for y in range(n) if y!=x and y not in adjB[x] and y not in adjM[x]]
        if not R: return False
        y=min(R,key=lambda y:len(adjB[y]&adjM[x]))
        if turn(x,y,2): return True
def pay(n,x,k,adjM,adjB,claim,Z):
    # close pairs at x, those outside Z first; then those to vertices with least waste
    if k<=0: return
    c=[v for v in range(n) if v!=x and v not in adjB[x] and v not in adjM[x]]
    c.sort(key=lambda v:(v in Z,len(adjB[v]&adjM[x])))
    for v in c[:k]: claim(x,v)
def mk(zsize,split):
    def b(n,q,k,x,y,adjM,adjB,claim,phase,rnd):
        Z=range(n//2,n//2+zsize)
        if phase==1:
            for i in Z:                       # part of the claims go into a closed set Z
                if k<=(1-ZF)*q: break
                for j in Z:
                    if j<i and k>(1-ZF)*q and claim(i,j): k-=1
            s=set(Z); 
            dx=len(adjB[x]); dy=len(adjB[y])
            ax=int(round(split*k)) if len(adjM[x])>1 else k//2
            pay(n,x,ax,adjM,adjB,claim,s); pay(n,y,k-ax,adjM,adjB,claim,s)
        else: pay(n,x,k,adjM,adjB,claim,set(Z))
    return b
if __name__=="__main__":
    rnd=random.Random(1)
    for q in map(int,sys.argv[1:]):
        star=(q+1)*(q+2)//2+2
        print("q",q,"star needs n =",star,"; (q^2+q)/2 =",(q*q+q)//2)
        for T in (0,1,2,3,5):
            worst=0
            for ZF in (0,.02,.1,.3):
                for split in (.5,.75,.9,1):
                    zs=int((2*max(T,1)*ZF*q)**.5)+1
                    B=mk(zs,split); lo,hi=q+3,star+5*q
                    while lo<hi:
                        m=(lo+hi)//2
                        if play(m,q,T,B,rnd): hi=m
                        else: lo=m+1
                    worst=max(worst,lo)
            print("  T",T,"best of these Breakers holds up to n =",worst-1,"  gain of Maker over the star /q = %.2f"%((star-worst)/q),flush=True)
