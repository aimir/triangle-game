"""Constants in the proof of the star lemma (Lemma 3 of lower/lower2.tex, without v_0) as used in counting.tex."""
from mpmath import mp, mpf, sqrt, pi, tan, tanh, findroot
import random
mp.dps = 30
# S(s) = sum over all integers u of 1/(s+u(u+1)) = 2 sum_{u>=0} 1/((u+1/2)^2+c^2), c^2 = s-1/4;  closed form: (pi/c) tanh(pi c)
mx = 0
for k in range(0, 4000):
    s = mpf(4)*mpf('1.01')**k; c = sqrt(s-mpf(1)/4); S = pi/c*tanh(pi*c); mx = max(mx, S*sqrt(s))
s = mpf(4); direct = sum(1/(s+u*(u+1)) for u in range(-20000, 20000)); c = sqrt(s-mpf(1)/4)
print("closed form against direct sum at s=4:", mp.nstr(pi/c*tanh(pi*c), 8), mp.nstr(direct, 8)); print("max of S(s) sqrt(s) for s>=4: %s (text: 5)" % mp.nstr(mx, 6))
# last step: 30A1/sqrt(G)+1800A0/G+1800 (+6 with v_0) <= G/2 and 1800/sqrt(G) <= 30, G = 4000+60 sqrt(A0)+16 A1^(2/3)
random.seed(2); bad = 0; mxr = 0      # exact enough only with mpf: the ratio tends to 1 for A_0 -> infinity
for _ in range(40000):
    A0 = random.choice([0, 1, random.random()*10, 10**random.uniform(0, 60)]); A1 = random.choice([0, 1, 10**random.uniform(0, 40)]); A0 = mpf(A0); A1 = mpf(A1)
    G = 4000+60*sqrt(A0)+16*A1**(mpf(2)/3); r = (30*A1/sqrt(G)+1800*A0/G+1806)/(G/2); mxr = max(mxr, r); bad += r > 1 or 1800/sqrt(G) > 30
print("final inequality: violations", bad, ", largest left/right 1 - %s" % mp.nstr(1-mxr, 5))
bad = sum(60*x**.5 > 1800+x/2+1e-9 for x in [k/7 for k in range(200000)]); print("60 sqrt(G) <= 1800+G/2: violations", bad)
# the version that follows from star_win (Lean): m0^2+m0+1+8A1/m0+64A0/m0^2 with m0 = max(24, (8 sqrt A0)^(1/2), 2 A1^(1/3)) against 4000+60 sqrt(A0)+16 A1^(2/3)
bad = bad2 = 0
for _ in range(200000):
    A0 = random.choice([0, 1, 10**random.uniform(0, 60)]); A1 = random.choice([0, 1, 10**random.uniform(0, 40)]); m = max(24, (8*A0**.5)**.5, 2*A1**(1/3))
    L = m*m+m+1+8*A1/m+64*A0/m**2; bad += L > 4000+60*A0**.5+16*A1**(2/3); bad2 += L > 601+3*A0**.25+16*A0**.5+8*A1**(2/3)+2*A1**(1/3)+1e-9*L
print("star_win gives the used form: violations", bad, "; even with 601+16 sqrt(A0)+3 A0^(1/4)+8 A1^(2/3)+2 A1^(1/3): violations", bad2)
