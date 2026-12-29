#!/bin/sh
# Negative controls: each line breaks one constant in a copy of a check program; the program must then report VIOLATED. Written by an AI agent.
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
ctl(){ sed "$3" "$1" > "$d/c.py"; cmp -s "$d/c.py" "$1" && echo "PATTERN NOT FOUND: $2"; printf '%-72s %s\n' "$2" "$(python3 "$d/c.py" 1 30 2>&1 | grep -c VIOLATED) line(s) VIOLATED"; }
ctl middle_pair_check.py 'growth: factor 1-eps replaced by 0.4' 's/(1-ep)\*gn+w.max/0.4*gn+w.max/'
ctl middle_pair_check.py 'delta Q: 3 beta/2n replaced by 0.2 beta/n' 's/1\.5\*beta\/n\*gb/0.2*beta\/n*gb/'
ctl middle_pair_check.py 'threats at least 1.5 (Loss+Loss)' 's/thr-L(a,b)-L(b,a)/thr-1.5*(L(a,b)+L(b,a))/'
ctl middle_pair_check.py 'Psi with 2 beta in place of beta' 's/np.exp((1-ep)\*beta\*(Ds/np.exp((1-ep)*2*beta*(Ds/'
ctl middle_load_check.py 'loads (b): 3(Theta-1) replaced by Theta-1' 's/3\*(Th-1)-/1*(Th-1)-/'
ctl middle_load_check.py 'loads (b): only the first of the three sets' 's/~(sets\[x\]\[0\]|sets\[x\]\[1\]|sets\[x\]\[2\])/~(sets[x][0])/'
