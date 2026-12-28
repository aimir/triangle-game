"""The example of transfer2/transfer.tex, Section 8, point 2, in model P with outcomes at v resolved ('R' node of ptree.py).
v (tiny, special: only claims made in its own plays close its pairs) is played on everything to level z.  Then the sets are split into + (open to v) and - (closed to v).
Maker joins A to the rest C to level l at C, may raise only A- (the vertices closed to v) further, and goes back to v.  Ordinary v = same tree without 'special'.
usage: point2.py beta step      (step = largest increase of any level per time step; a step near 1 gives false wins)"""
import sys
from ptree import *
be=float(sys.argv[1]);h=float(sys.argv[2]);z1=1-np.sqrt(max(0,1-2/be));worst=0
for z in (.1,.3,.6):
    ph=min(1,(1-z)**2*1.03)
    for a in ((.05,.15,.4) if len(sys.argv)<4 else [float(sys.argv[3])]):
        for l in (.15,.4):
            c=1-a;m=[a*ph,a*(1-ph),c*ph,c*(1-ph),0.];r=[]
            def star(n): return [((4,),(2,),1.05/m[2],n,[]),((4,),(0,),1.05/m[0],n,[]),((4,),(0,),.3*(1-z)/m[0],n//2,[((4,),(2,),1.05/m[2],n,[])])]
            for sp in ([4],[]):
                n=int(np.ceil(1.05/h));N=lambda d:int(np.ceil(d*max(a,c)/h));t=[((4,),(0,1,2,3),z,int(np.ceil(z/h)),[('R',4,ph,(0,2),(1,3),[((0,1),(2,3),l/a,N(l/a),star(n)+[((1,),(2,3),.3/a,N(.3/a),star(n))])])])]
                r.append(Tree(be,m,t,special=sp).solve(20,3e-3))
            worst=max(worst,r[0][0]);print('beta %g z %.1f |A| %.2f l %.2f: special v %.4f (bound %.4f), ordinary v %.4f'%(be,z,a,l,*r[0],r[1][0]),flush=True)
print('largest value %.4f, exact star %.4f'%(worst,z1))
