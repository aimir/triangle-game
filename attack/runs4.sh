#!/bin/bash
# main adaptive test with the corrected launch semantics; two processes: bash runs4.sh 1 & bash runs4.sh 2
cd "$(dirname "$0")"
if [ "$1" = 1 ]; then
python3 menu.py 2.02 XY 28 4 1 0 > out/menu_XY.txt
else
[ -s out/menu_XX.txt ] || python3 menu.py 2.02 XX 28 4 1 0 > out/menu_XX.txt
python3 menu.py 2.02 XR 28 4 1 0 > out/menu_XR.txt
fi
