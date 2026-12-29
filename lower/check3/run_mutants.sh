#!/bin/bash
# negative controls for ladder_check.cpp: the checks must fail
D=$(mktemp -d); cd "$(dirname "$0")"
sed 's/left=q; if(real)/left=2*q; if(real)/' ladder_check.cpp > $D/1.cpp
sed 's/if(D>=(K+1)\*m\*q){stopped=true;break;}/;/; s/bool below=D+q<(K+1)\*m\*q;/bool below=true;/' ladder_check.cpp > $D/2.cpp
for i in 1 2; do g++ -O2 -march=native -std=c++17 -o $D/$i $D/$i.cpp; done
echo "NEGATIVE CONTROL 1: Breaker makes 2q claims per turn, the checks count q"; for b in 0 2 3; do $D/1 64 4 2 4 $b 0 0 1; done
echo "NEGATIVE CONTROL 2: Maker does not obey the stop rule"; for b in 1 4 5; do $D/2 64 4 2 4 $b 0 0 1; done
rm -r $D
