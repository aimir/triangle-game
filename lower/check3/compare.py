"""Lemma 3 (main) of counting.tex against the other lower bounds: gain g in 'Maker wins if q <= sqrt(2n)+g' (up to o(1)), as a function of ln q."""
from math import *
al = 1/240**2
def ladder(lq): K = floor(lq/300); return -1.5 if K < 1 else 0.74*K-2
def ladder_exact(lq): K = floor(lq/300); return -1.5 if K < 1 else -(1.75+al/2-K*(0.75-3*al))
def T2(lq): s = floor(sqrt(lq/log(2)/17)); return .5-32*2.0**-s if s >= 8 else -.5     # rate.tex Theorem 2, first statement; -1/2: lower.tex
prev = None
for k in range(600, 6001):
    lq = k/2; b = "ladder" if ladder(lq) > T2(lq) else "older"
    if b != prev: print("from ln q = %6.1f (n with about %d digits): %s is better (ladder %.2f, exact constant %.2f; older %.3f)" % (lq, 2*lq/log(10)+1-log10(2), b, ladder(lq), ladder_exact(lq), T2(lq))); prev = b
print("small exact values (small_cases.log): q*(8) = 3 >= %.2f, q*(9) = 3 >= %.2f (Theorem 1 with C = 3)" % (sqrt(16)+log(8)/1000-3, sqrt(18)+log(9)/1000-3))
# all n >= 2 with the star only, as long as ln n < 1499: exact star value, q*(n) >= least q with (q+1)(q+2) >= 2n-2
bad = 0; q = 0
for n in range(2, 200001):
    while (q+1)*(q+2) < 2*n-2: q += 1
    bad += q < sqrt(2*n)+log(n)/1000-3
print("Theorem 1 with C = 3 from the star alone, n = 2..200000: violations", bad)
