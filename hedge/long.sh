# long searches for rule 1 close to beta = 2; output long.txt.  star = level at which a star dies, 1-sqrt(1-2/beta)
for b in 2.005 2.0005; do for r in ".3 1 0" ".5 1 0" ".5 1 1"; do set -- $r
 echo "== beta $b reserve $1 (1-X)^$2 TZ $3 star $(python3 -c "print(round(1-(1-2/$b)**.5,4))")"
 (./plan $b 1e-4 1 $1 21 50 .002 $2 $3 & ./plan $b 1e-6 1 $1 22 50 .002 $2 $3 & wait) | cut -c1-120
 (./search $b 1 $1 6 10 1e-4 31 110 $2 $3 & ./search $b 1 $1 9 14 1e-5 32 110 $2 $3 & wait)
 (./search $b 1 $1 12 20 1e-4 33 110 $2 $3 & ./search $b 1 $1 4 8 1e-3 34 110 $2 $3 & wait)
done; done
