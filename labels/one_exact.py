"""One label: rigorous two-sided bounds for beta_1* (labels.tex, Section 1), checked in exact rational arithmetic.
upper: G and phi piecewise linear on a grid. a G(b)+b G(a) is bilinear on each grid cell, so it is enough to check corners; phi with slope -s on a cell needs s (G-beta phi)>=1 at both ends.
lower: necessary discrete condition. With D_k = phi(a_{k+1})-phi(a_k), a_k decreasing, averaging (C) over a in cell k, b in cell l and Jensen:
   b' d/D_k + a' d/D_l + beta (b' phi(a_k) + a' phi(b_l)) <= beta   with the midpoints a', b' of the cells (a, b independent and uniform).   Multipliers lam>=0 with sum_k 2 sqrt(A_k C_k d) > beta sum lam contradict it.
usage: one_exact.py upper beta N | lower beta N"""
import sys,numpy as np,highspy
from fractions import Fraction as Q
from math import isqrt
def lp(c,rows,lo,hi):   # min c x, rows (dict, ub)
    h=highspy.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1);n=len(c);L=highspy.HighsLp();L.num_col_=n;L.num_row_=len(rows)
    L.col_cost_=np.array(c,float);L.col_lower_=np.array(lo,float);L.col_upper_=np.array(hi,float);L.row_lower_=np.full(len(rows),-1e30);L.row_upper_=np.array([u for _,u in rows],float)
    st=[0];ix=[];vl=[]
    for D,_ in rows:
        for j,v in D.items(): ix.append(j);vl.append(v)
        st.append(len(ix))
    L.a_matrix_.format_=highspy.MatrixFormat.kRowwise;L.a_matrix_.start_=np.array(st);L.a_matrix_.index_=np.array(ix);L.a_matrix_.value_=np.array(vl,float)
    h.passModel(L);h.run();s=h.getSolution();return np.array(s.col_value),-np.array(s.row_dual)
def grid(N): return [Q(N-k,N) for k in range(N+1)]
def solve(be,N,low):   # cutting planes; low: necessary system (corners shifted), else sufficient system on corners
    a=[float(x) for x in grid(N)];d=1/N;n=2*N+1   # D_0..D_{N-1}, R_0..R_{N-1} (R_k ~ d/D_k), t
    tan=[(k,d/v) for k in range(N) for v in (.3,1.,2.)];rows0=[]
    for k in range(N):
        for l in range(k,N):
            D={}
            if low: A,B=a[k]-d/2,a[l]-d/2
            def add(j,v): D[j]=D.get(j,0)+v
            if low:
                add(N+k,B);add(N+l,A)
                for i in range(k): add(i,be*B)
                for i in range(l): add(i,be*A)
                add(2*N,-1.);rows0.append((D,be))
    if not low:   # grid points i<=j, G_i = beta phi_i + P_i, P_i >= R of both neighbouring cells; n: P_i are columns 2N+1..3N+1
        for i in range(N+1):
            for c in (i-1,i):
                if 0<=c<N: rows0.append(({N+c:1.,2*N+1+i:-1.},0.))
            for j in range(i,N+1):
                D={2*N:-1.}
                for q,w in ((i,a[j]),(j,a[i])):
                    D[2*N+1+q]=D.get(2*N+1+q,0)+w
                    for c in range(q): D[c]=D.get(c,0)+be*w
                rows0.append((D,be))
    ex=0 if low else N+1
    for it in range(60):
        rows=rows0+[({N+k:-1.,k:-d/v**2},-2*d/v) for k,v in tan]
        x,lam=lp([0]*(2*N)+[1]+[0]*ex,rows,[1e-7]*N+[0]*N+[-9]+[0]*ex,[1]*N+[99]*N+[9]+[99]*ex);g=max(d/x[k]-x[N+k] for k in range(N))
        if g<1e-7: break
        tan+=[(k,x[k]) for k in range(N) if d/x[k]-x[N+k]>1e-9]
    return x,lam[:len(rows0)]
def sq(q):   # rational lower bound for sqrt
    s=10**18;return Q(isqrt(q.numerator*s*s//q.denominator),s)
if __name__=='__main__':
    be=float(sys.argv[2]);N=int(sys.argv[3]);b=Q(sys.argv[2]);a=grid(N);d=Q(1,N)
    if sys.argv[1]=='upper':
        x,_=solve(be,N,False);print('LP value %.5f'%x[2*N]);ph=[Q(0)]
        for k in range(N): ph.append(ph[-1]+Q(int(x[k]*(1+1e-7)*10**12)+1,10**12))
        # G at grid points: smallest value allowed by the slopes on both neighbouring cells
        s=[(ph[k+1]-ph[k])/d for k in range(N)];G=[b*ph[k]+max([1/s[j] for j in (k-1,k) if 0<=j<N]) for k in range(N+1)]
        w=max(a[i]*G[j]+a[j]*G[i] for i in range(N+1) for j in range(i,N+1));print('beta',sys.argv[2],'N',N,'phi(0)=%.4f'%float(ph[-1]),'exact max of a G(b)+b G(a) - beta = %.3e'%float(w-b),'CERTIFIED (C_beta)' if w<=b else 'fails')
    else:
        x,lam=solve(be,N,True);print('LP value %.5f'%x[-1]);L=[Q(int(max(v,0)*10**9),10**9) for v in lam];A=[Q(0)]*N;W=[Q(0)]*N;i=0;tot=Q(0)
        for k in range(N):
            for l in range(k,N):
                v=L[i];i+=1
                if v: tot+=v;p,q=a[l]-d/2,a[k]-d/2;A[k]+=v*p;W[k]+=v*p;A[l]+=v*q;W[l]+=v*q
        lhs=Q(0);C=Q(0)   # C_k = beta * sum_{m>k} W_m
        for k in reversed(range(N)): lhs+=2*sq(A[k]*C*b*d);C+=W[k]
        print('beta',sys.argv[2],'N',N,'exact: lhs - beta*sum = %.3e (sum %.3f)'%(float(lhs-b*tot),float(tot)),'CERTIFIED: (C_beta) impossible' if lhs>b*tot else 'no certificate')
