# args: beta seconds ; for several reserves a0(1-X)^p: leftover (OBJ 2) and two-sided S (CT .05)
b=$1;t=$2
for r in ".5 1" "1 1" "2 1" "1 .5"; do set -- $r
 ./search $b 1 $1 5 9 1e-4 61 $t $2 0 0 2 > q1 & ./search $b 1 $1 8 14 1e-5 62 $t $2 0 0 2 > q2 & wait
 ./plan $b 1e-4 1 $1 63 $t .002 $2 0 > q3 & ./search $b 1 $1 9 14 1e-5 64 $t $2 0 .05 1 > q4 & wait
 echo "beta $b a0 $1 p $2 | leftover $(grep -o 'best S [-0-9.]*' q1) $(grep -o 'best S [-0-9.]*' q2) | host plan $(grep -o 'best S [-0-9.]*' q3) | two-sided $(grep -o 'best S [-0-9.]*' q4)"
done; rm -f q1 q2 q3 q4
