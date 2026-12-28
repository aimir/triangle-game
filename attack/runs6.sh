#!/bin/bash
# stronger menu: long second macro play (level .8) that may start after every trunk step; Breaker's best answer.  Then the last open X x R cell.
cd "$(dirname "$0")"
export ALLM=1 ML=.8
for c in ".392 .558" ".25 .25" ".08 .4" ".15 .6"; do python3 xr.py 2.02 XY $c 14 6 150 1.06 1.003 1.15; done > out/long_macro.txt
unset ALLM ML
python3 xr.py 2.02 XR .25 .08 28 4 150 1.03 1.06 1.02 > out/xr_last.txt
