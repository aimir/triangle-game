# all searches of this folder; needs ./gsearch (g++ -O3 -march=native -o gsearch gsearch.cpp). at most 2 processes. Output: runs.txt
# columns after gsearch: beta K P rule h seed seconds al lam mmin mode
{
# (a) with the rules of stars.tex
for x in "3 .665" "3 .5" "3 .3" "4 .665" "4 .85" "4 .95"; do set -- $x; for s in 11 12; do echo "./gsearch 2.005 8 9 $1 .005 $s 40 $2 .06 .002 1"; done; echo "./gsearch 2.005 6 6 $1 .0025 13 60 $2 .06 .002 1"; done
# controls: the same rules outside their range, and 'each star spends on itself only'
echo "./gsearch 2.005 8 9 3 .005 11 60 .73 .06 .002 1"; echo "./gsearch 2.005 8 9 3 .005 11 60 .8 .06 .002 1"; echo "./gsearch 2.005 8 9 2 .005 11 60 .5 .06 .002 1"; echo "./gsearch 2.005 8 9 4 .005 11 60 .5 .06 .002 1"
# rule G, small active mass, all plays
for s in 21 22 23; do echo "./gsearch 2.005 5 6 0 .005 $s 60 .075 .17"; echo "./gsearch 2.002 6 8 0 .005 $s 60 .075 .17"; done; echo "./gsearch 2.005 5 6 0 .0025 24 90 .075 .17"
# controls from random starts: first clean pairs with S>.95 resp. .9, then rule G; and own bulk pairs only
for s in 21 22; do echo "CLEAN=.95 ./gsearch 2.005 5 6 10 .005 $s 90 .075 .17"; echo "CLEAN=.9 ./gsearch 2.005 5 6 10 .005 $s 90 .075 .17"; echo "./gsearch 2.005 5 6 2 .005 $s 60 .075 .17"; done
# theorem B: H of any mass, star types of mass .004 each (mode 2; the rule needs small stars), then larger stars
for a in .1 .3 .6 .9; do echo "./gsearch 2.005 5 7 5 .005 61 60 $a .17 .002 2"; done; echo "./gsearch 2.005 5 7 5 .0025 62 60 .5 .17 .002 2"; echo "./gsearch 2.005 5 7 5 .005 63 60 .5 .17 .02 2"
# rule G beyond the theorem: all plays, then (b) H first, then (c) hosts
for a in .15 .22 .3 .5 .8; do echo "./gsearch 2.005 5 7 0 .005 31 90 $a .17"; done
for a in .1 .3 .6; do echo "./gsearch 2.005 5 7 0 .005 41 60 $a .17 .002 2"; echo "./gsearch 2.005 5 7 0 .0025 42 60 $a .17 .002 2"; done
for a in .1 .22 .4 .6; do echo "./gsearch 2.005 6 9 0 .005 51 60 $a .17 .002 3"; echo "./gsearch 2.005 6 9 0 .0025 52 60 $a .17 .002 3"; done
} | xargs -d '\n' -P 2 -I{} sh -c '{}' > runs.txt
