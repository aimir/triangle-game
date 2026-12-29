"""Summary of star_check.log."""
import re
S = (open('star_check.log').read()+open('star_reserve.log').read()).split('\n'); sec = 'main'; g = {}
for l in S:
    if l.startswith('NEG'): sec = 'control'; continue
    if l.startswith('HOW'): sec = 'reserve'; continue
    if not l.startswith('q='): continue
    k = (sec, 'q='+l.split('q=')[1].split()[0], 'Gamma const,sqrt(A0),A1: '+re.search(r'Gamma=([\d.,]+)', l).group(1))
    a = g.setdefault(k, [0, 0, 0, 0]); a[0] += 1; a[1] += 'Maker has no move' in l; a[2] += '[W_j<=' in l; a[3] += any(x in l for x in ('[X_1>', '[X_j>', '[F_j<', '[D_j<', '[allowed y'))
for k in g: print(k, 'runs %d, Maker does not win %d, bound for W broken %d, other claims broken %d' % tuple(g[k]))
