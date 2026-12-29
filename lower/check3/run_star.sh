#!/bin/bash
# star_check.cpp: the star lemma with the constants of the text, with 600+16 sqrt(A_0)+8 A_1^(2/3) (follows from the Lean version), and a negative control. $1 = binary, $2 = main (star_check.log) or rest (star_reserve.log)
B=$1
if [ "$2" = main ]; then
for a in 1 4 16; do for sh in 0 1 2 3 4 5; do for br in 0 1 2 3 4 5; do for ch in 0 1; do $B 100 5 3 $a 5 0.5 $sh $br $ch 1; $B 100 5 3 $a 5 0.5 $sh $br $ch 1 600 16 8; done; done; done; done
for sh in 0 1 2 3 4 5; do for br in 0 2 4; do $B 200 6 4 4 20 1 $sh $br 1 2; done; done
fi
[ "$2" = main ] && exit
echo "NEGATIVE CONTROL (Gamma far too small)"
for sh in 0 1 2 3 4 5; do for br in 0 5; do $B 100 5 3 4 5 0.5 $sh $br 1 1 0 0.5 0; done; done
echo "HOW MUCH RESERVE IS NEEDED: Gamma = c sqrt(A_0), A_1 = 0"
for c in 1 1.5 2 3 4 6; do for a in 4 16; do for sh in 0 1 2 3 4 5; do for br in 0 2 5; do $B 100 5 3 $a 0 0.5 $sh $br 1 1 0 $c 0; done; done; done; done
