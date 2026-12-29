# Exact / numerical check of every inequality used in lower.tex (independent of star_sim.py).
import math
from fractions import Fraction as F
def T_(q): return (q-1).bit_length()              # ceil(log2 q)
ok=True
def chk(name,c):
    global ok; ok&=bool(c); print(("ok   " if c else "FAIL ")+name)
# 1. sum over Z of 1/(s+u(u+1)) <= 2/s + pi/sqrt(s-1/4) <= 5/sqrt s  for s>=4
def S(s,U=200000): 
    t=2*sum(1/(s+u*(u+1)) for u in range(U)); return t+2/(U-1)   # tail bound added
w=[(S(s,20000),2/s+math.pi/math.sqrt(s-.25),5/math.sqrt(s)) for s in (4,4.5,5,7,10,30,100,282,1000,1e4,1e6)]
chk("sum bound, s>=4 (max ratio true/bound %.3f)"%max(a/c for a,b,c in w),all(a<=b*(1+1e-9)+1.1e-4 and b<=c for a,b,c in w))
# 2/sqrt s + pi/sqrt(1-1/(4s)) decreases in s, value at 4:
chk("value at s=4 is %.3f <=5"%(1+math.pi/math.sqrt(1-1/16)),1+math.pi/math.sqrt(1-1/16)<=5)
# 2. constants
chk("sqrt(10) t+50<=5t at t=150^(2/3)=%.3f (needs t>=%.3f)"%(150**(2/3),50/(5-10**.5)),150**(2/3)>=50/(5-10**.5) and 150**(2/3)>28 and 28>=50/(5-10**.5))
chk("10 sqrt G <= 50+G/2",all(10*math.sqrt(g)<=50+g/2+1e-9 for g in range(0,100000)))
# 3. identity of the theorem, exact
bad=0
for q in list(range(150,400))+[1000,12345]:
    for d in range(1,T_(q)+1):
        L_minus_n1=F(-d-q*d+q-1)
        rhs=F((q+1-d)*(q+2-d),2)
        need=F(q*q+q,2)+2-F(d,2)+F(d*d,2)
        bad+= (rhs-L_minus_n1!=need) or need>F(q*q+q,2)+2+F(T_(q)**2,2)
chk("identity n-1 >= (q^2+q)/2+2-d/2+d^2/2+Gamma, exact, all d<=T",bad==0)
# 4. (cond) => n>2T(q+1)
def cond(q): return (q*q+q)/2+2+T_(q)**2/2+10*(T_(q)*q)**(2/3)   # lower bound for n-1
chk("(cond) => n>2T(q+1), q=150..3e5 and powers of 2 up to 2^200",all(cond(q)+1>2*T_(q)*(q+1) for q in range(150,300000)) and all((2**e)**2//2>2*(e+1)*(2**(e+1)+1) for e in range(8,200)))
chk("  text version: 75q>=2.02Tq for T<=37, 2(q+1)<=2.02q for q>=150",75>=2.02*37 and 2*151<=2.02*150)
# 5. asymptotic statement: smallest C that works for n large, over a range of n
def Cneeded(n):
    # worst case over the rounding: q = sqrt(2n)-1/2-eta exactly, then n-1-(q^2+q)/2 = eta sqrt(2n)-eta^2/2-7/8
    q=math.sqrt(2*n)-.5; T=math.ceil(math.log2(q)); need=2+T*T/2+10*(T*q)**(2/3)
    for i in range(1,4000):
        C=i/20; eta=C*n**(-1/6)*math.log(n)**(2/3)
        if eta*math.sqrt(2*n)-eta*eta/2-7/8>=need: return C,round(eta,4)
print("   (C, eta) needed for n=10^k:",{k:Cneeded(10**k) for k in (6,8,10,12,15,20,30,60,100)}," (limit of C: %.2f)"%(10/2**.5*(math.log2(math.e)/2**.5)**(2/3)))
# 6. from which q on is (cond) better than the plain star, n-1>(q+1)(q+2)/2 ?
def star(q): return (q+1)*(q+2)/2+1
qs=[q for q in range(150,1200000,50) if cond(q)<star(q)]
last=max(q for q in range(150,1200000,50) if cond(q)>=star(q))
print("   (cond) beats the star for some q from",qs[0],"and always from about",last,"; n ~ %.1e .. %.1e"%(star(qs[0]),star(last)))
# 7. small boards, given exact values: q* >= smallest q with (q+1)(q+2)/2>=n-1 ; sqrt(2n)-1/2 for comparison
for n,qs_ in ((4,1),(5,2),(6,2),(7,2),(8,3),(9,3)):
    ce=math.ceil(math.sqrt(2*n-2)-1.5-1e-12)
    print("   n=%d exact q*=%d  star bound %d  sqrt(2n)-1/2=%.2f"%(n,qs_,ce,math.sqrt(2*n)-.5),"<-- error term is needed here" if math.sqrt(2*n)-.5>qs_ else "")
    ok&=ce==qs_
print("ALL OK" if ok else "SOMETHING FAILED")
