# objective: S itself (Maker wins in P iff > 1). args: seeds and starting schedules; rule 1 without cleaning unless stated
case $1 in
a) ./search 2.005 4 7 1 800 .01 51 200 .15 5e-3 0 v1 9 12 1; ./search 2.02 4 7 1 800 .01 52 200 .15 5e-3 0 v3 9 12 1; ./search 2.02 4 7 1 800 .01 53 300 .15 5e-3 0 "" 9 12 1;;
b) ./search 2.005 4 7 1 800 .01 54 150 .15 5e-3 0 v1 .95 12 1; ./search 2.02 5 8 1 800 .01 55 250 .15 5e-3 0 v4 9 12 1; ./search 2.005 3 6 1 800 .01 56 300 .15 5e-3 0 "" 9 12 1;;
esac
