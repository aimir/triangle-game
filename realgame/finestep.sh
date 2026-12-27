# searches with fine steps from the start (h = .0025), because the two-star failure of rule 1c is invisible at h = .01.  objective S, args as in final.sh
case $1 in
c) ./search_rg 2.005 4 6 1 800 .0025 61 200 .15 5e-3 0 v6 .95 12 1;;   # control: rule 1c, must find S > 1
a) ./search_rg 2.005 4 6 1 800 .0025 62 400 .15 5e-3 0 v6 9 12 1;;
b) ./search_rg 2.005 4 7 1 800 .0025 63 400 .15 5e-3 0 "" 9 12 1;;
esac
case $1 in d) ./search_rg 2.005 4 6 1 800 .0025 64 400 .15 5e-3 0 "" .95 12 1;; esac   # control: rule 1c from random starts
