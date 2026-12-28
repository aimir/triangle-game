#!/bin/bash
# Replays every stored schedule with step h and h/4. Needs: g++ -std=c++17 -O3 -march=native -ffast-math -o trace trace.cpp   (binary path in $T)
T=${T:-./trace}
r(){ e=$1;be=$2;ru=$3;pi=$4;f=$5;for h in .002 .0005; do echo "$f beta $be rule $ru pi $pi $e h $h: $(env $e $T $be $ru $pi $h sched/$f.txt | tail -1)";done;}
echo "-- controls: rule N (2) loses"; r NM=0 2.02 2 0 plan5_ruleN; for c in control1 control2 control3; do r NM=0 2.02 2 0 $c; done
echo "-- rule top (8), plans of Propositions 4 and 5 (in the three-play plans S is taken at u x C, see the maxS column of trace)"
r NM=0 2.5 8 0 plan4_top_b2.5; r NM=0 2.02 8 0 plan4_top_b2.02; r NM=0 2.05 8 0 plan3_top_b2.05; r NM=0 2.05 8 0 plan3_top_fails
echo "last play u x C of the three-play plan: largest S at the pair (u,C) = (0,2)"; for f in plan3_top_b2.05 plan3_top_fails; do for h in .002 .0005; do echo "$f h $h: $($T 2.05 8 0 $h sched/$f.txt | grep "^1 x 4" | cut -d" " -f4-6)"; done; done
echo "-- rule M (3, NM=0)"; r NM=0 2.002 3 .2 M.2_S; r NM=0 2.002 3 .4 M.4_S; r NM=0 2.002 3 .4 M.4_ratio; r NM=0 2.002 3 .6 M.6_ratio
echo "-- rule L (3, NM=1)"; r NM=1 2.02 3 .2 L.2_S; r NM=1 2.02 3 .2 L.2_S_fine; r NM=1 2.02 3 .2 L.2_ratio
echo "-- variants that lose"; r "NM=1 TG=2" 2.02 3 .2 L.2_TG2_win; r NM=1 2.02 7 0 rule7_win
echo "-- hand plan 'closed stars' that fails"; r NM=1 2.002 3 .2 closed_stars; r NM=0 2.002 3 .4 closed_stars
