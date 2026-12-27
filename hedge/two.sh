# two-sided pairs only (both ends contribute at least CT); output two.txt
for b in 2.0005 2.02; do for CT in .05 .15; do for r in 0 1; do
 (./search $b $r .3 6 10 1e-4 41 100 1 0 $CT & ./search $b $r .3 9 14 1e-5 42 100 1 0 $CT & wait) | grep "best\|sched\|levels"
done; done; done
