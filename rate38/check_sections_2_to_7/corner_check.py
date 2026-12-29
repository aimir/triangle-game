# Independent grid check of Theorem "corner" (part2_v1.tex, Section 6). Written by an AI agent.
# Worst case over all data allowed by (H1)-(H6) after the only two "shape" facts:
#   int_0^y t(1-t) phi dt >= min over 0<=phi<=1 with integral I  (computed exactly by rearrangement, not with the paper's bound)
# Variables: Y=<phi>, Delta, I. Errors are put at their maximal allowed values.
import numpy as np
R31=31.0
def mingain(I,y):
    # exact minimum of int_0^y t(1-t) phi, 0<=phi<=1, int phi=I: t(1-t) is concave, so the minimising set is [0,u] u [y-v,y], u+v=I
    # weight at u equals weight at y-v if possible, else all at 0
    G=lambda s: s*s/2-s**3/3
    u=np.linspace(0,1,101)[None,:]*I[:,None]
    v=I[:,None]-u
    val=G(u)+G(y)-G(y-v)
    return val.min(axis=1)
def worst(w,y,case4=False,e_shift=0.0):
    e2=e4=1e-6*y; e3=e4p=1e-3*y; e5=3e-3*y
    D=np.linspace(0,w*w+e2,61)
    # refine near the lower end
    y0=max(0,2*y-y*y-e5)
    Y=np.concatenate([y0+(1-y0)*np.linspace(0,1,120)**3])
    DD,YY=np.meshgrid(D,Y,indexing='ij')
    A=(YY-np.maximum(w*w-DD,-e2)-e2-np.sqrt(R31*YY*(DD+e4))-e4p-e3)/2.002
    A=np.maximum(A,0).min(axis=1)   # for every Delta
    # largest I for every Delta
    I=np.linspace(0,y,401)
    if y<w: Imax=np.full(D.shape,y)
    else:
        g=.999*mingain(I,y)
        cap=1.25*w*w-(0 if case4 else D)
        cap=np.broadcast_to(cap,D.shape)
        # g is increasing in I
        Imax=np.interp(cap,g,I,left=0,right=y)
    S1=w+A-Imax
    return S1.min()
h=lambda x:.5*x*(1-x)
best={}
def rec(name,val,w,y):
    if name not in best or val<best[name][0]: best[name]=(val,w,y)
rng=np.random.default_rng(1)
import math
for w in np.concatenate([np.geomspace(1e-7,.0101,45)]):
    for s in np.concatenate([np.linspace(.25,4,61),np.geomspace(4,1e5,40)]):
        y=w*s
        inA=(w<=.0101 and y<=.0101); inB=(y<=.901 and w<=y/9.9)
        if not(inA or inB): continue
        M=max(w,y)
        if y<=w: nm='ii'
        else: nm='iii'
        rec(nm,(worst(w,y)-max(h(1-w),h(y)))/M,w,y)
        if y>=w and w<=5e-6: rec('iv',(worst(w,y,True)-max(h(1-w),h(y)))/M,w,y)
for y in np.linspace(.0101,.901,60):
    for w in y/9.9*np.concatenate([np.linspace(.02,1,40)]):
        rec('iii',(worst(w,y)-max(h(1-w),h(y)))/max(w,y),w,y)
        rec('iiiB',(worst(w,y)-max(h(1-w),h(y)))/max(w,y),w,y)
for k,v in best.items(): print(k,'min (1-S-max h)/M = %.4f at w=%.3g y=%.3g (needed .01)'%v)
