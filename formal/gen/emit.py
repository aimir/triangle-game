"""Write the certificate as Lean files.

usage: emit.py OUTDIR DATA0.pkl DATA1.pkl ...

The DATA files are the output of certdata.py; together they must contain all leaves. The program
writes OUTDIR/Part*.lean (one theorem `sqN : Sq a b w` per leaf of the quadtree) and OUTDIR/Tree.lean
(the theorem `sq_all : Sq 0 0 512`, which joins them).
"""
import os, pickle, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from certlib import *

PARTS = 12
MOD = 'TriangleGame.GroupModel.Cert'
CERT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../pairrule/s1cert_all.txt')
out = sys.argv[1]
data = {}
for f in sys.argv[2:]:
    data.update(pickle.load(open(f, 'rb')))
tree, leaves = read_cert(CERT)
assert sorted(data) == list(range(len(leaves)))

def leaf_text(i, d):
    va0, va1, vb0, vb1 = d['V']
    ts = ',\n'.join('[' + ',\n'.join(tr_text(t) for t in r) + ']' for r in d['trees'])
    return ('def l%d : LeafN := ⟨%d, %d, %d,\n  %s,\n  %s,\n  %s,\n  [%s]⟩\n\n'
            'theorem sq%d : Sq %d %d %d := leaf_sound l%d (by decide +kernel)\n\n' % (
                i, d['r'], d['nu'], d['y0'] + 2 * B, row_text(d, 0), row_text(d, 1),
                ', '.join('(%d)' % v for v in (va0, va1, vb0, vb1)), ts,
                i, d['a'], d['b'], d['s'], i))

# parts of about the same size
text = {i: leaf_text(i, data[i]) for i in data}
parts = [[] for _ in range(PARTS)]
size = [0] * PARTS
for i in sorted(text, key=lambda i: -len(text[i])):
    k = size.index(min(size))
    parts[k].append(i)
    size[k] += len(text[i])
for k, p in enumerate(parts):
    o = 'module\n\npublic import TriangleGame.GroupModel.Leaf\n\n'
    o += '/-! Part of the certificate, written by `gen/emit.py`. The kernel of Lean checks the numbers. -/\n\n@[expose] public section\n\n'
    o += 'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option linter.style.longLine false\n\n'
    o += 'namespace TriangleGame.GroupModel.Cert\n\nopen Chk Chk.Tr\n\n'
    o += ''.join(text[i] for i in sorted(p)) + 'end TriangleGame.GroupModel.Cert\n'
    open(os.path.join(out, 'Part%d.lean' % k), 'w').write(o)

def term(t, ind):
    k, a, b, w = t[:4]
    p = ' ' * ind
    if k == 'leaf': return p + 'sq%d' % t[4]
    if k == 'order': return p + '(Sq.order (by decide))'
    if k == 'axis': return p + '(Sq.axis (by decide) (by decide))'
    if k == 'sum': return p + '(Sq.sum (by decide))'
    if k == 'both':
        def best(d):
            return min((d * d / (2 * r / 1000) + nu_bound(r * 10**9) / U, r * 10**9) for r in range(1, 86))[1]
        r, r2 = best(1 - a / 512), best(1 - b / 512)
        return p + ('(Sq.both (r := %d) (ν := %d) (r\' := %d) (ν\' := %d) (by decide +kernel) (by decide +kernel)\n'
                    '%s  (by decide) (by decide) (by norm_num))' % (r, nu_bound(r), r2, nu_bound(r2), p))
    assert k == 'split'
    c = t[4]
    return p + '(Sq.split (a := %d) (b := %d) (w := %d)\n%s)' % (
        a, b, w // 2, '\n'.join(term(x, ind + 1) for x in c))

o = 'module\n\npublic import TriangleGame.GroupModel.Quad\n' + ''.join('public import %s.Part%d\n' % (MOD, k) for k in range(PARTS))
o += '\n/-! The squares of the certificate cover everything. Written by `gen/emit.py`. -/\n\n@[expose] public section\n\n'
o += 'namespace TriangleGame.GroupModel.Cert\n\ntheorem sq_all : Sq 0 0 512 :=\n'
o += term(tree, 1) + '\n\nend TriangleGame.GroupModel.Cert\n'
open(os.path.join(out, 'Tree.lean'), 'w').write(o)
