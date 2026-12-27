#!/bin/bash
sed -E 's/lq=1.0 eps=0.000 //;s/ \| Q>q:([0-9]+) s123>q:([0-9]+) \| dmax=[0-9.]+ Mmax=([0-9.]+) max\(D-b\)\/n=([0-9.]+) \| exU=([-0-9.]+)@([0-9.]+) exN=([-0-9.]+)@([0-9.]+)/ | \1,\2 M\3 D\4 U\5@\6 N\7@\8/;s/ \| e\(nu<.9\).*\| e\(/ | e(/;s/exceed>.05\/.10\/.15 per u/exc/;s/seed=/s/;s/ hedge=/ h/;s/ ell=/ l/;s/ rt=/ /;s/breaker_ok/ok/;s/T-T=.*prot/prot/' | sort -V
