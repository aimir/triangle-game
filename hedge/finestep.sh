# leftover and largest S with step .002 inside the search (instead of .02)
export BS=1 CAP=1e9 STEP=.002
for x in "2.0005 1 .4 4 8 1e-4 101 300 1 0 0 2" "2.0005 1 .4 5 9 1e-4 102 300 1 0 0 2"; do ./search_d $x | cut -c1-300; done
