# parameter sets found by climb.py (Maker 'forced'); levels hi/lo given relative to X0=1-sqrt(1-2/beta) where noted
U="mk=forced m=1 nb=1.19 kf=0.203 c4=0.019 s0=0 set=0.365 mar=0.032 kap=0.89 stopU=0.722 c1=0 c2=2.051 c3=0 K=13 lev=0.626 rr=0 fin=0.2"      # best vs hedge=0 ell=0
O="mk=forced m=1 nb=1.197 kf=0.224 c4=0.019 s0=0 set=0.365 mar=0.032 kap=0.966 stopU=0.722 c1=0 c2=2.111 c3=0.254 K=14 lev=0.626 rr=0 fin=0.234"  # best vs hedge=0 ell=1
H="mk=forced m=3 nb=1.4 kf=0.189 c4=0.272 s0=0 set=0.176 mar=0 kap=0.89 stopU=1.27 c1=0 c2=2.051 c3=0 K=13 lev=0.626 rr=0 fin=0.418"  # best vs hedge=1 ell=1 n=2000
G="mk=forced m=2 nb=1.224 kf=0.25 c4=0 s0=0 set=0.272 mar=0.198 kap=0.8 stopU=1.103 c1=0 c2=1.843 c3=0.03 K=26 lev=0.538 rr=0 fin=2.981" # best vs hedge=1 ell=1 n=1000
V="mk=forced m=1 nb=1.197 kf=0.3 c4=0.019 s0=0 set=0.365 mar=0.032 kap=0.966 stopU=0.722 c1=0 c2=2.111 c3=0.254 K=14 lev=0.626 rr=0 fin=0.234"  # overload: many raised vertices of equal level, beats hedge=0 ell=1
A1="mk=forced mu=3 m=1 nb=1.197 kf=0.397 c4=0 s0=0 set=0.365 hi=0.558 lo=0.53 mar=0.272 kap=0.978 stopU=0.722 c1=0 c2=2.111 c3=0.275 K=14 lev=0.685 rr=0 fin=0.2"  # best vs full strategy, n=4000 beta=2.14
A2="mk=forced mu=1 m=1 nb=1.437 kf=0.3 c4=0.218 s0=0 set=0.381 hi=0.608 lo=0.295 mar=0.015 kap=0.966 stopU=0.7 c1=0 c2=2.111 c3=0.431 K=14 lev=0.635 rr=2 fin=0.2"  # n=2000 beta=2.14
A3="mk=forced mu=1 m=1 nb=1.197 kf=0.3 c4=0.019 s0=0 set=0.028 hi=0.579 lo=0.372 mar=0.032 kap=0.966 stopU=0.83 c1=0 c2=2.111 c3=0.154 K=16 lev=0.626 rr=2 fin=0.234" # n=2000 beta=2.3
C1="mk=forced rounds=1 m=1 nb=0.75 kf=1 hi=0.62 lo=0.3 s0=0 set=0.2 mar=0.05 kap=0.95 stopU=0.8 c1=0 c2=1.5 c3=0.5 c4=1.5 K=6 lev=0.75 rr=0 fin=0.3"  # classical forced sequence, one target
C4="mk=forced rounds=1 m=4 nb=2 kf=1 hi=0.6 lo=0.3 s0=0 set=0.1 mar=0.05 kap=0.95 stopU=0.8 c1=1 c2=1 c3=0.5 c4=1.5 K=6 lev=0.75 rr=1 fin=0.5"  # four targets
C5="mk=forced rounds=1 m=4 nb=2 kf=1 hi=0.6 lo=0.3 s0=0 set=0.1 mar=0.05 kap=0.95 stopU=0.8 c1=3 c2=0 c3=0 c4=1.5 K=6 lev=0.75 rr=1 fin=0.5"  # four targets, partners chosen to raise target pairs
