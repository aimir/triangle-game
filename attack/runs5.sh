#!/bin/bash
# trunk X x R: 1 = cells left open by menu.py, long limit; 2 = larger X
cd "$(dirname "$0")"
if [ "$1" = 1 ]; then
for c in ".03 .03" ".08 .03" ".08 .08" ".08 .15"; do python3 xr.py 2.02 XR $c 28 4 100 1.045 1.03 1.06; done > out/xr_hard.txt
else
for c in ".15 .08" ".25 .08" ".4 .08" ".15 .15" ".25 .15" ".4 .15" ".15 .03" ".25 .03" ".4 .03"; do python3 xr.py 2.02 XR $c 28 4 80 1.045 1.03; done > out/xr_large.txt
fi
