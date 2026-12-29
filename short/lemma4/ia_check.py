#!/usr/bin/env python3
"""Rigorous interval-arithmetic certificate for the two inequalities left open
by the hand proof (see the appendix of short.tex):
  (A)  F(t,s,theta,y) > 0  on  0<=t<=1, s,theta,y in [0,1]      (region z <= 3t/4)
  (B)  Delta - U > 0       on  1e-4 <= t <= 4/7, 3t/4 <= z <= 1-t, 0<=Q<=z
Arithmetic: numpy float64 intervals, every +,-,*,/,sqrt result widened outward by
one ulp (these operations are correctly rounded in IEEE 754).  The only other
elementary function used is log1p (in a lower bound for Lambda_2(g)/g^2 when
g >= 0.02), whose result is shrunk by the relative factor 1-2^-40, far more than
any libm error.  Boxes are bisected until the lower bound is positive."""
import time, numpy as np
import ia_A, ia_B2
jobs=[('A',0.0,0.33334,1),('A',0.33333,1.0,2),
      ('B',1e-4,1e-3,1),('B',1e-3,0.05,1),('B',0.05,0.33334,1),('B',0.33333,0.5715,2)]
tot=0; allok=True
for reg,a,b,r in jobs:
    t0=time.time()
    if reg=='A': ok,done,_=ia_A.run(a,b,r)
    else: ok,done,_=ia_B2.run(a,b,r)
    tot+=done; allok&=ok
    print("region %s  t in [%g,%g]  K-regime %d : %s, %d boxes, %.1fs"%(reg,a,b,r,'VERIFIED' if ok else 'FAILED',done,time.time()-t0))
print("ALL VERIFIED" if allok else "SOME FAILED", "total boxes", tot)
