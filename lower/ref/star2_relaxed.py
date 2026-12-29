# Test of the second star lemma (lower2.tex): Gamma = 4000 + 60 sqrt(A0) + 16 A1^(2/3) + 36 sqrt(B).
# Breaker gets everything that the proof allows: waste w_j = 3 D_j/L_j + 3 min(1,B/L_j), and D_{j+1} = D_j + g_j + 6(A0+G_j)/L_j.
# Free claims off the centre (g): in total gt, made as soon as L <= l0. We look for the smallest slack with which Maker still wins.
import math
def play(q,d0,s,A0,A1,B,gt,l0):
    d=d0; L=(q+1-d)*(q+2-d)/2+s; G=0.; D=float(A1)
    while True:
        if L<=0: return False
        w=min(d,3*D/L+3*min(1,B/L)); thr=d-w
        if thr>q: return True
        fr=q-thr; g=min(fr,gt-G) if L<=l0 and G<gt else 0
        D+=6*(A0+G)/L+g; G+=g; L-=1+fr-g; d+=1
def slack(*a):
    q,d0,*r=a; lo,hi=0,40*q*30
    while lo<hi:
        m=(lo+hi)//2
        if play(q,d0,m,*r): hi=m
        else: lo=m+1
    return lo
worst=0
for q,d0 in ((300,3),(2000,5)):
    for A0,A1,B in ((0,0,0),(q,0,0),(q*q//100,0,0),(q*q//4,0,0),(0,q,0),(0,20*q,0),(0,0,q*q//100),(0,0,q*q//4),(q*q//100,3*q,q*q//100)):
        G=4000+60*A0**.5+16*A1**(2/3)+36*B**.5; b=(0,0,0)
        for gt in (0,30,300,3000):
            for l0 in ([0] if gt==0 else [10,100,1000,10000]):
                b=max(b,(slack(q,d0,A0,A1,B,gt,l0),gt,l0))
        worst=max(worst,b[0]/G)
        print("q=%5d A0=%8d A1=%6d B=%8d  Gamma=%8.0f  slack needed %6d = %.3f Gamma (g=%d, L<=%d)"%(q,A0,A1,B,G,b[0],b[0]/G,b[1],b[2]),flush=True)
print("worst ratio %.3f (must be <= 1)"%worst)
