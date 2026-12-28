#!/bin/sh
# usage: sh mk.sh outdir    (float for the search, double for the check)
O="-O3 -march=native -ffast-math -mprefer-vector-width=512"
g++ $O -DREAL=float -o $1/hunt hunt.cpp && g++ $O -DREAL=float -o $1/replayf replay.cpp && g++ $O -o $1/replay replay.cpp
g++ $O -o $1/huntd hunt.cpp   # double: needed with EXT=1
g++ $O -DREAL=float -o $1/climb climb.cpp
g++ $O -DREAL=float -o $1/answer answer.cpp
# prep: withdrawn, see NOTES.md
g++ $O -o $1/prep prep.cpp
