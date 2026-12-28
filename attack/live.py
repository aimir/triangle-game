"""Adaptive Maker with a trunk of small steps of ONE play A x B (A = B: inside a set) and attacks that may be launched after every step ('live' semantics of ptree.py:
the step in which Breaker closes the trunk pair can still be followed by an attack).  The trunk is one path, so Breaker's only yes/no choice on it is the step j
at which he closes the pair; value = min over j of the program with the trunk cut at j.  Attacks end in a tiny star, whose early closing needs no variable below vmin."""
import sys,time
from ptree import *
VMIN=.5
def solve(be,m,A,B,L,N,att,js=None,tl=20,own=False,verbose=False):
    """L: level step of the trunk (level = density * larger side).  att(j): list of attack nodes.  returns (value, bound, best j, exact?)"""
    ma=max(sum(m[a] for a in A),sum(m[b] for b in B));best=(9.,None);lows=[];ok=True
    for j in js or range(1,N+1):
        nd=[]
        for i in reversed(range(1,j+1)): nd=[(A,B,L/ma,1,att(i)+nd,2 if i==j else False)]
        v,b=Tree(be,m,nd,live=True,vmin=VMIN,own=own).solve(tl,3e-3);lows.append(b);ok&=v-b<.01
        if verbose: print('    close at step %d: value %.4f bound %.4f'%(j,v,b),flush=True)
        if v<best[0]: best=(v,j)
    return best[0],min(lows),best[1],ok
