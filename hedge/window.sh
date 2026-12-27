# long test of reserves inside the window at beta = 2.0005; output window.txt
b=2.0005;t=100
for r in ".5 1" ".65 1" ".4 1"; do set -- $r; echo "== a0 $1 p $2"
 (./search $b 1 $1 5 9 1e-4 71 $t $2 0 0 2 & ./search $b 1 $1 6 11 1e-4 72 $t $2 0 0 2 & wait) | grep "best\|sched\|levels\|leftover" | cut -c1-330
 (./search $b 1 $1 8 14 1e-5 73 $t $2 0 0 2 & ./search $b 1 $1 4 8 1e-3 74 $t $2 0 0 2 & wait) | grep "best\|sched\|levels\|leftover" | cut -c1-330
 (./plan $b 1e-4 1 $1 75 $t .002 $2 0 & ./plan $b 1e-6 1 $1 76 $t .002 $2 0 & wait) | cut -c1-120
 (./search $b 1 $1 9 14 1e-5 77 $t $2 0 .05 1 & ./search $b 1 $1 6 10 1e-4 78 $t $2 0 .05 1 & wait) | grep "best" | cut -c1-200
done
