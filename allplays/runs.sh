#!/bin/bash
# usage: bash runs.sh <directory for binaries> <lane 1 or 2> ; every line of the output files starts with "#" + the exact command. Time-limited random searches: values vary a little between machines.
B=$1; cd "$(dirname "$0")"
if [ "$3" != nobuild ]; then for p in gs hs layer replay refine; do g++ -O3 -march=native -ffast-math -o $B/$p $p.cpp; done; fi
W="ELL=.05 LAM=.3 TT=.35 SIGW=.55 GAM=.4 MU=.1"   # practical parameters of rule W; the proved parameters are in constants.py
go(){ f=$1; shift; echo "# $*" >> $f; (export PATH=$B:$PATH; eval "$*") | grep -vE '^ (play|m )' | cut -c1-260 >> $f; }
if [ $2 = 1 ]; then
 O=runs_general.txt; echo "== all plays, all masses: rules that fail (the last two: 4030 = levelling without need, 5020 = need-first with a closing phase)" > $O
 for r in 1 20 421 423 3010 3020 4001 4004 4030 5020; do p=1; [ $r = 3010 -o $r = 3020 ] && p=.5; [ $r = 5020 ] && p=.4; go $O QUIET=1 gs 2.005 4 6 $r .005 1 25 .003 $p 0; done
 echo "== rule N (need-first, code 4020), same settings, then larger ones" >> $O
 for s in 1 2; do go $O QUIET=1 gs 2.005 4 6 4020 .005 $s 60 .003 1 0; done
 go $O QUIET=1 gs 2.005 5 8 4020 .0025 7 240 .002 1 0
else
 O=runs_small.txt; echo "== class: mass of level > .05 at most CAP. rule W = 6000; controls: 1 pure, 6001 W without the closing phase, 6002 W without levelling" > $O
 for r in 1 6001 6002; do go $O $W CAP=.08 QUIET=1 gs 2.005 5 8 $r .005 1 45 .003 1 0; done
 for s in 1 2; do go $O $W CAP=.08 QUIET=1 gs 2.005 5 8 6000 .005 $s 90 .003 1 0; done
 go $O $W CAP=.05 QUIET=1 gs 2.002 6 10 6000 .0025 3 150 .001 1 0
 echo "== layered attack, pair (u,v), value r=(S-x)/(1-x), x = larger level; r >= 1 means S >= 1 (KEY=3)" >> $O
 for r in 1 6001 6002 6000 4020; do go $O $W CAP=.08 KEY=3 ROUNDS=3 layer 2.0002 7 $r .005 1 60 .06 .0005 "| grep -E 'beta|alpha'"; done
 go $O $W CAP=.08 KEY=3 ROUNDS=2 layer 2.0002 9 6000 .005 2 90 .04 .0002 "| grep -E 'beta|alpha'"
 go $O KEY=3 ROUNDS=2 layer 2.0002 9 4020 .005 2 90 .15 .0002 "| grep -E 'beta|alpha'"
 (cd $B; export $W; ./replay 2.005) > replay.txt
fi
