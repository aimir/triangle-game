"""Write Lean files in which the kernel checks the leaves of the certificate.

usage: emit.py DATA.pkl OUTDIR

DATA.pkl is the output of certdata.py.  One file per leaf.
"""
import os, pickle, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from certlib import *

for idx, d in pickle.load(open(sys.argv[1], 'rb')).items():
    o = 'import TriangleGame.GroupModel.Check\nnamespace TriangleGame.GroupModel.Chk\nopen Tr\n'
    o += 'set_option maxRecDepth 100000\n'
    for k, n in ((0, 'ra'), (1, 'rb')):
        o += 'def %s : RowN :=\n  %s\n' % (n, row_text(d, k))
    o += 'def ts : List (List Tr) := [\n'
    o += ',\n'.join('[' + ',\n'.join(tr_text(t) for t in r) + ']' for r in d['trees']) + ']\n'
    o += 'theorem c1 : rowDataOk %d %d ra = true := by decide +kernel\n' % (d['r'], d['nu'])
    o += 'theorem c2 : rowDataOk %d %d rb = true := by decide +kernel\n' % (d['r'], d['nu'])
    o += 'theorem c3 : nuOk %d %d = true := by decide +kernel\n' % (d['r'], d['nu'])
    o += 'set_option maxHeartbeats 0 in\n'
    o += 'theorem c4 : cellsOk ra.kw ra.n rb.kw rb.n ra.lines rb.lines %d rb.sides ra.sides ts = true := by\n' % (d['y0'] + 2 * B)
    o += '  decide +kernel\nend TriangleGame.GroupModel.Chk\n'
    open(os.path.join(sys.argv[2], 'leaf%d.lean' % idx), 'w').write(o)
