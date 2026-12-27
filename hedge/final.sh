# confirmation runs with the corrected simulator sim_c.h: BS=1 (B shrinks with T), CAP=1e9 (atypical partners available as long as the average is > 0)
export BS=1 CAP=1e9
b=${1:-2.0005}; t=${2:-100}
f(){ grep "best\|sched\|levels" | cut -c1-300; }
for r in ".5 1" ".4 1" ".3 1" ".35 -1"; do set -- $r; echo "== beta $b a0 $1 p $2 (leftover of a plain star $(python3 -c "print(round(2/$b-1,6))"))"
 echo "-- leftover, random starts"; (./search_d $b 1 $1 5 9 1e-4 81 $t $2 0 0 2|f & ./search_d $b 1 $1 7 12 1e-4 82 $t $2 0 0 2|f & wait)
 echo "-- leftover, started from the known plans 1-3; two-sided pairs"; (PLAN=1 ./search_d $b 1 $1 5 9 1e-4 83 $t $2 0 0 2|f & PLAN=2 ./search_d $b 1 $1 5 9 1e-4 84 $t $2 0 0 2|f & wait)
 (PLAN=3 ./search_d $b 1 $1 5 9 1e-4 85 $t $2 0 0 2|f & ./search_d $b 1 $1 9 15 1e-5 86 $t $2 0 .05 1|f & wait)
 echo "-- host plan"; (./plan_c $b 1e-4 1 $1 87 40 .002 $2 0|cut -c1-120 & ./plan_c $b 1e-6 1 $1 88 40 .002 $2 0|cut -c1-120 & wait)
done
