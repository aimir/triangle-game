#!/bin/bash
# all runs of ladder_check.cpp, one core; about 3 GB of memory at most. $1 = binary
B=$1
for b in $(seq 0 13); do
 for mk in 0 1 2; do for s in 1 2; do $B 64 4 2 4 $b $mk 0 $s; done; done          # K=2, alpha=1/4
 $B 256 8 2 4 $b 0 0 1; $B 256 8 2 4 $b 1 0 1; $B 64 8 2 16 $b 0 0 1               # alpha=1/8, and the constant 16 of the text
 $B 32 4 3 4 $b 0 0 1; $B 32 4 3 4 $b 1 0 1                                        # K=3
 for mk in 0 1 2; do $B 2000 8 1 4 $b $mk 1 1; done; $B 1000 16 1 16 $b 0 1 1      # K=1, real game: every threat is answered
done
