for f in .3 .7; do for x in ".02 .1" ".1 .4" ".4 .95"; do for p in AA AZA ZAZA; do timeout 80 python3 onev4.py $p 2 7 60 $x 2 C $f 2>/dev/null | grep -v WARN; done; done; done
