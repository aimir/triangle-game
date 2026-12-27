for b in "2.02 800" "2.005 3000"; do set -- $b; for s in attack3 KL KLKL macro steer; do ./search $1 9 13 1 $2 .02 7 110 .15 5e-3 .1 $s; done; ./search2L $1 6 9 1 $2 .02 8 240 .15 5e-3 .1; done
