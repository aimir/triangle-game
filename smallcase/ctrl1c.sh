# positive control with the original simulator and rule 1c (../realgame/replay2.cpp, schedule 6, beta 2.005): S must exceed 1. args: directory for the binary
g++ -O3 -march=native -o ${1:-.}/replay2 ../realgame/replay2.cpp && for h in .005 .0025 .00125; do timeout 100 ${1:-.}/replay2 6 2.005 800 12 .003 $h; done
