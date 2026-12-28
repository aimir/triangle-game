"""Adaptive Maker, corrected launch semantics.  Three macro types X, Y, R (masses x, y, 1-x-y).  Trunk = one play (XX, XY, XR, or X(YR)) in small steps; after EVERY step
Maker may launch any attack of a fixed menu: a tiny star from X, Y or R played on one type, or on one type to an intermediate level and then on another; or a macro play followed by a star.
Breaker does not know when or which.  His yes/no choice on the trunk is the level c at which he closes the pair (c on a grid, or never: then Maker stops at level cmax).
Printed value = smallest one over c, found placement = survival of this whole tree at this step size (values below VMIN are not resolved).
usage: menu.py beta trunk(XX|XY|XR|XA) star_steps trunk_steps out_of part [OWN=1 in the environment: control with the handicapped Breaker]"""
import sys,time,os
from ptree import *
VM=.9     # S<=.9 at every open played pair is what is asked for; smaller values are printed as .9
ML=float(os.environ.get('ML','.2'))     # level of the second macro play
def menu(m,n):
    K=3;at=[]
    def st(i,seq): 
        nd=[]
        for t,l,k in reversed(seq): nd=[((3+i,),(t,),l/m[t],k,nd)]
        return nd[0]
    for i in range(3):
        big=max(range(3),key=lambda t:m[t]);at.append(st(i,[(big,1.05,n)]))
        for s in range(3):
            if s!=big: at.append(st(i,[(s,min(.35,.6*m[s]+.05),max(3,n//4)),(big,1.05,n)]))
    return at
def macro(m,n):      # after the trunk: a second macro play, then a star from either side
    out=[]
    for a,b in ((0,2),(1,2),(0,1)):
        M=max(m[a],m[b]);l=ML/M;nd=[((3+i,),(2,),1.05/m[2],n,[]) for i in (a,b)]
        out.append(((a,3+a),(b,3+b),l,max(3,int(np.ceil(ML/.07))),nd))
    return out
def ev(be,m,kind,n,j0,own=False,tl=25):
    A,B={'XX':((0,),(0,)),'XY':((0,),(1,)),'XR':((0,),(2,)),'XA':((0,),(1,2))}[kind];A=A+tuple(3+a for a in A);B=B+tuple(3+b for b in B)
    m=list(m)+[0.]*3;ma=max(sum(m[a] for a in A),sum(m[b] for b in B));mi=min(sum(m[a] for a in A),sum(m[b] for b in B));cm=.5 if kind=='XX' else .95;best=(9.,None);low=9.
    sm=ma+mi      # closing density with all claims on the pair: XX: 1/beta (hand calculation in NOTES); two sets: d-d^2(sm)/2 = 1/beta
    dc=1/be if kind=='XX' else (1-np.sqrt(max(0,1-2*sm/be)))/sm
    cs=sorted({round(min(cm,dc*ma*f),4) for f in ((1.01,1.05,1.15,1.4,1.8,2.5) if kind=='XX' else (1.003,1.02,1.06,1.15,1.3,1.6))}|{cm})
    for c in cs:
        nd=[]
        for i in reversed(range(1,j0+1)): nd=[(A,B,c/j0/ma,1,menu(m,n)+(macro(m,n) if i==j0 else [])+nd,2 if (i==j0 and c<cm) else False)]
        v,b=Tree(be,m,nd,live=True,vmin=VM,own=own).solve(tl,5e-3);low=min(low,b)
        if v<best[0]: best=(v,c)
        if v<=VM+1e-4: break
    return best+(low,)
if __name__=='__main__':
    be=float(sys.argv[1]);kind=sys.argv[2];n=int(sys.argv[3]);j0=int(sys.argv[4]);P=int(sys.argv[5]);p=int(sys.argv[6]);own=bool(os.environ.get('OWN'));z1=1-np.sqrt(max(0,1-2/be))
    G=[(x,y) for x in (.03,.08,.15,.25,.4) for y in (.03,.08,.15,.25,.4) if x+y<.9 and not(kind in('XX','XR') and y>.2)]
    for x,y in G[p::P]:
        t=time.time();v,c,b=ev(be,(x,y,1-x-y),kind,n,j0,own);print('beta %g trunk %s x %.2f y %.2f: value %.4f bound %.4f closing level %s %.0fs %s'%(be,kind,x,y,v,b,c,time.time()-t,'' if v<=z1+1e-3 else ('MAKER CANDIDATE' if b>z1+1e-3 else 'UNRESOLVED')),flush=True)
