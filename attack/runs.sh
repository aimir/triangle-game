#!/bin/bash
# searches of this folder; at most two processes: bash runs.sh 1 & bash runs.sh 2
# columns: see the headers of search.py and local.py.  OWN=1 = handicapped Breaker (claims only on the played pair), positive control
cd "$(dirname "$0")"
if [ "$1" = 1 ]; then
OWN=1 python3 search.py 2.02 101 300 4 0 .05 .1 .08 macro - .05 > out/ctrl_macro.txt
python3 search.py 2.0 102 600 4 2 .02 .1 .1 any - .1 > out/any_102.txt
python3 search.py 2.005 103 600 5 1 .01 .1 .1 any - .15 > out/any_103.txt
python3 local.py 2.005 104 500 4 0 .02 .1 .02 > out/local_104.txt
else
python3 local.py 2.02 201 500 4 1 .02 .1 .02 > out/local_201.txt
python3 search.py 2.02 202 400 3 2 .05 .1 .1 any - .05 1 > out/special_202.txt
python3 search.py 2.02 203 400 4 2 .1 .1 .1 any - .1 1 > out/special_203.txt
python3 local.py 2.005 204 500 3 1 .02 .1 .02 > out/local_204.txt
OWN=1 python3 local.py 2.02 205 200 4 0 .03 .1 .05 > out/ctrl_local.txt
fi
