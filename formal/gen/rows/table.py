"""Prints the table of multipliers in TriangleGame/Row/Kind.lean, one line of 15 decimal numbers for each `Line`."""
import os, re
from fractions import Fraction as F
here = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(here, '../../TriangleGame/Row/Kind.lean')).read()
src = src[src.index('def table'):src.index('def Corner')]
src = src[src.index(':=') + 2:src.index('/--')]
nums = [F(int(a), int(b or 1)) for a, b in re.findall(r'(\d+)(?:/(\d+))?', src)]
assert len(nums) == 19 * 15
def dec(x):
    n = x * 10**5
    assert n.denominator == 1
    return '%d.%05d' % divmod(n.numerator, 10**5)
for i in range(19):
    print(' '.join(dec(x) for x in nums[15 * i:15 * i + 15]))
