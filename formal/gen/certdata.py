"""Turn the cell trees of cells.cpp into the integer certificate of the Lean checker.

usage: certdata.py CELLFILE OUT.pkl

CELLFILE is the output of cells.cpp.  Every number is recomputed here in exact integer
arithmetic; the program stops with an error if a cell does not pass.
"""
import os, pickle, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from certlib import *

CERT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../pairrule/s1cert_all.txt')
_, leaves = read_cert(CERT)
lines = open(sys.argv[1]).read().split('\n')
pos, out, t0 = [0], {}, time.time()
while pos[0] < len(lines) and lines[pos[0]]:
    idx = int(lines[pos[0]].split()[1])
    pos[0] += 1
    d = leaf_data(leaves[idx])
    m, st = d['m'], {'min': U, 'local': 0}
    d['trees'] = [[solve_tree(d, i, j, 0, 0, 0, 0, lines, pos, st) for j in range(m)] for i in range(m)]
    out[idx] = d
    print(idx, st, '%.0fs' % (time.time() - t0), flush=True)
pickle.dump(out, open(sys.argv[2], 'wb'))
