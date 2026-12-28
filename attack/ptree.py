"""Model P against a finite tree of Maker plays: Breaker's best non-anticipating placement of the free claims.
Independent of smallcase/treelp.py (own code, other time stepping).  For a fixed tree the densities d are known, so with W = F*rho everything is
LINEAR in F: cost of lowering F_xy = m_x m_y rho_xy, S linear in F, budget beta(1-S) linear in F.  The only non-convex choice is "close the played pair".
Time step: d at the midpoint, F averaged over the step (second order).
Types: list of masses.  Mass 0 = a "tiny" set: it changes nothing for the others; a play tiny x macro lowers only the tiny set's own F.
Node ('R', t, phi, plus, minus, children): outcome of the random claims at the special type t is used by Maker, see the comment in walk().
special: tiny types whose pairs are closed only by claims made in their own plays (the exceptional vertex of transfer.tex, Section 8, point 2);
  such a type must have density 0 when it starts.  Breaker sees it from the start.
Node of a tree: (A, B, amt, steps, children[, closable]).  A, B tuples of types; amt = increase of the density d (for tiny A: same unit).
  steps: int or list of fractions.  Several children = Maker chooses after seeing the position; Breaker's F is shared up to the branching point.
  A play whose pair is closed is void, and so is the rest of that path.
Value v = min over placements of the largest S at which a played pair is still open, taken at the START of each step ('lo') -> v is a slight underestimate (at most one step of S).
  The MILP bound returned is valid for every placement at this step size; a placement found shows Breaker's survival at this step size.
"""
import numpy as np, highspy, time, os
BIG=1.5
class LP:
    def __init__(s): s.lb=[];s.ub=[];s.it=[];s.st=[0];s.ix=[];s.vl=[];s.rl=[];s.ru=[]
    def var(s,l,u,i=0): s.lb.append(l);s.ub.append(u);s.it.append(i);return len(s.lb)-1
    def row(s,D,ru,rl=-np.inf):
        for j,v in D.items():
            if v!=0: s.ix.append(j);s.vl.append(v)
        s.st.append(len(s.ix));s.rl.append(rl);s.ru.append(ru)
def add(D,j,v): D[j]=D.get(j,0.)+v
class Tree:
    def __init__(s,beta,m,tree,extra=(),special=(),target=None,cap=.93,own=False,vmin=0.,live=False):
        s.live=live   # True: a launch from the end of a step is possible iff the pair was open at the START of that step (closing it does not void the launch)
        s.vmin=vmin;s.zs={};s.log=[]   # log: every yes/no variable in order of creation with its predecessor and data
        # vmin>0: value max(vmin,...); no binary is made while S cannot exceed vmin (much smaller programs)
        s.own=own or bool(os.environ.get('OWN'))   # handicapped Breaker (control): free claims only on the played pair
        s.target=target;s.cap=cap
        s.special=frozenset(special)
        s.beta=beta;s.m=np.array(m,float);s.K=len(m);s.P=LP();s.v=s.P.var(vmin,3 if target is None else cap);s.u=s.P.var(0,3);s.e=s.P.var(0,2);s.P.row({s.v:1.,s.e:-1.},1.);s.rec=[];s.extra=extra
        K=s.K;one=s.one=s.P.var(1,1);g0=[0]*K
        for i,x in enumerate(sorted(s.special)): g0[x]=i+1
        F0={(x,y):one for x in range(max(g0)+1) for y in range(x,max(g0)+1)};s.walk(tree,np.zeros((K,K)),g0,F0,None,())
    def rho(s,d): return np.maximum(0,1-s.beta*(d*s.m)@d)
    def S(s,D,d,r,g,F,a,b,c):
        for k in range(s.K):
            if s.m[k]==0: continue
            if r[k,b]>1e-12 and d[a,k]>0: add(D,F[s.key(g,k,b)],c*s.m[k]*d[a,k])
            if r[k,a]>1e-12 and d[b,k]>0: add(D,F[s.key(g,k,a)],c*s.m[k]*d[b,k])
    def lin(s,d,g,F,a,b): D={};s.S(D,d,s.rho(d),g,F,a,b,1.);return D
    @staticmethod
    def key(g,a,b): x,y=g[a],g[b]; return (x,y) if x<y else (y,x)
    def walk(s,nodes,d,g,F,z0,path,zl=None,last=None):
        P=s.P;K=s.K;m=s.m;be=s.beta
        zc=z0
        for idx,nd in enumerate(nodes):
            if nd[0]=='R':
                # resolve: the pairs at the tiny special type t are looked at one by one.  All macro types were one group for t, open share f = F_t.
                # Maker puts all vertices still open to t into the set 'plus' (total share phi of the mass), all others into 'minus' (closed to t).
                _,t_,phi,plus,minus,ch=nd;G={};ng=[]
                for a in range(K):
                    k=(g[a],a in plus,a in minus);G.setdefault(k,len(G));ng.append(G[k])
                n=len(G);par=[0]*n;F2={}
                for a in range(K): par[ng[a]]=g[a]
                for x in range(n):
                    for y in range(x,n): F2[(x,y)]=F[(min(par[x],par[y]),max(par[x],par[y]))]
                old=F[s.key(g,t_,plus[0])];vp=P.var(0,1);P.row({vp:phi,old:-1.},0.,0.)      # needs f <= phi: extra burden on Breaker, so survival claims stay valid
                zero=P.var(0,0)
                for a in plus: F2[s.key(ng,t_,a)]=vp
                for a in minus: F2[s.key(ng,t_,a)]=zero
                s.walk(ch,d,ng,F2,z0,path+(idx,));continue
            if last is not None: z0=zl if (set(nd[0]),set(nd[1])) not in (last,last[::-1]) else zc
            A,B,amt,ns,ch=nd[:5];clos=nd[5] if len(nd)>5 else True;G={};ng=[]
            for a in range(K):
                k=(g[a],a in A,a in B);G.setdefault(k,len(G));ng.append(G[k])
            n=len(G);par=[0]*n;mg=np.zeros(n);rep=[-1]*n
            for a in range(K):
                par[ng[a]]=g[a];mg[ng[a]]+=m[a]
                if rep[ng[a]]<0: rep[ng[a]]=a
            Fc={(x,y):F[(min(par[x],par[y]),max(par[x],par[y]))] for x in range(n) for y in range(x,n)}
            fr=[1./ns]*ns if isinstance(ns,int) else list(ns);dc=d.copy();z=z0;pk=path+(idx,)
            pairs={}
            for a in A:
                for b in B: pairs[s.key(ng,a,b)]=(a,b)
            a0,b0=A[0],B[0];dead=False;tiny=(mg[ng[a0]]==0 or mg[ng[b0]]==0);ti=ng[a0] if mg[ng[a0]]==0 else ng[b0]
            def wt(x,y):  # mass product of a played pair; for tiny plays per unit of the tiny mass
                if tiny: return mg[y] if mg[x]==0 else mg[x]
                return mg[x]*mg[y]*(.5 if x==y else 1)
            tot=sum(wt(*p) for p in pairs)
            spg={ng[x] for x in s.special}
            if s.live and path and any(Fc[p]!=s.one for p in pairs):      # the pair may be closed already when this play starts: then the play is void
                zs=P.var(0,1,1)
                for p in pairs: P.row({Fc[p]:1.,zs:1.},1.)
                if z is not None: P.row({z:1.,zs:-1.},0.)
                s.log.append(('start',zs,z,[Fc[p] for p in pairs]));z=zs
            zb=z
            for t,f in enumerate(fr):
                zb=z
                dd=amt*f;inc=np.zeros((K,K))
                for a in A:
                    for b in B: inc[a,b]=inc[b,a]=dd
                dm=dc+inc/2;de=dc+inc;r0=s.rho(dc);rm=s.rho(dm)
                if min(r0[a,b] for a,b in pairs.values())<=1e-12: dead=True;break   # closed by threats: play impossible, rest of the path void
                for p,(a,b) in pairs.items():
                    if r0[a,b]<=1e-12: continue
                    D={s.v:-1.};s.S(D,dc,r0,ng,Fc,a,b,1.)
                    if z is not None: add(D,z,-max(.1,sum(D.values())+1.01))   # row void once the path is void: S <= sum of all coefficients
                    P.row(D,0.)
                Fn={}
                for q,v in Fc.items():
                    ch_=(ti in q) if tiny else not (q[0] in spg or q[1] in spg)
                    if s.own and q not in pairs: ch_=False
                    Fn[q]=P.var(0,1) if ch_ else v
                    if ch_: P.row({Fn[q]:1.,v:-1.},0.)
                D={}
                for (x,y),v in Fc.items():
                    if Fn[(x,y)]==v: continue
                    if tiny: o=y if x==ti else x;c=mg[o]
                    else: c=mg[x]*mg[y]*(.5 if x==y else 1)
                    c*=rm[rep[x],rep[y]]/tot/dd
                    if c: add(D,v,c);add(D,Fn[(x,y)],-c)
                for p,(a,b) in pairs.items():
                    w=be*wt(*p)/tot/2;s.S(D,dm,rm,ng,Fc,a,b,w);s.S(D,dm,rm,ng,Fn,a,b,w)
                if z is not None: add(D,z,-max(.1,sum(max(0.,x) for x in D.values())-be))
                add(D,s.e,-BIG*be)   # only for v>1 (Maker has won): keeps the program feasible
                P.row(D,be)
                clo=clos and (s.vmin==0 or clos==2 or (s.live and ch) or z is not None or max(sum(s.lin(de,ng,Fn,a,b).values()) for a,b in pairs.values())>s.vmin)
                if clo or z is not None:
                    zn=P.var(1 if clos==2 and t==len(fr)-1 else 0,1,1) if clo else z   # closable=2: Breaker must have closed the pair at the end of this play
                    if clo:
                        s.zs[(pk,(t+1.)/len(fr))]=zn
                        for p in pairs: P.row({Fn[p]:1.,zn:1.},1. )
                        if z is not None: P.row({z:1.,zn:-1.},0.)
                        s.log.append(('end',zn,z,(de,list(ng),dict(Fn),list(pairs.values()))))
                else: zn=None
                if s.target: s.two(de,ng,Fn,zn)
                s.rec.append((pk,t,de,list(ng),dict(Fn),zn));Fc=Fn;z=zn;dc=de
            if dead: continue
            r0=s.rho(dc)
            if not ch:
                L=list(pairs.values())+[p for p in s.extra if p not in pairs.values()]
                for (a,b) in L:
                    if r0[a,b]<=1e-12: continue
                    D={s.v:-1.};s.S(D,dc,r0,ng,Fc,a,b,1.)
                    if z is not None: add(D,z,-max(.1,sum(D.values())+1.01))
                    if (a,b) not in pairs.values():
                        zz=P.var(0,1,1);P.row({Fc[s.key(ng,a,b)]:1.,zz:1.},1.);add(D,zz,-max(.1,sum(x for x in D.values() if x>0)))
                    P.row(D,0.)
            if s.live: s.walk(ch,dc,ng,Fc,z,pk,zb,(set(A),set(B)))
            else: s.walk(ch,dc,ng,Fc,z,pk)
    def two(s,d,g,F,z):   # target pair (a,b): closed, or T_a(b) <= u/2, or T_b(a) <= u/2 (objective u = two-sidedness)
        a,b=s.target;r=s.rho(d);P=s.P
        if g[a]==g[b] or r[a,b]<=1e-12: return
        Ds=[]
        for x,y in ((a,b),(b,a)):
            D={}
            for k in range(s.K):
                if s.m[k]>0 and r[k,y]>1e-12 and d[x,k]>0: add(D,F[s.key(g,k,y)],2*s.m[k]*d[x,k])
            Ds.append(D)
        if min(sum(D.values()) for D in Ds)<.1: return
        z1=P.var(0,1,1);z2=P.var(0,1,1);P.row({F[s.key(g,a,b)]:1.,z1:1.},1.)
        zz={z:-1.} if z is not None else {}
        for D,zc,base in ((Ds[0],{z1:-1.,z2:-1.},0),(Ds[1],{z1:-1.,z2:1.},1)):
            M=sum(D.values());E=dict(D);add(E,s.u,-1.)
            for j,c in list(zc.items())+list(zz.items()): add(E,j,c*M)
            P.row(E,M*base)
    def solve(s,tl=60,gap=2e-3,relax=False,fixz=None,cutoff=None):
        P=s.P;h=highspy.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1);h.setOptionValue('time_limit',float(tl))
        h.setOptionValue('mip_rel_gap',gap)
        n=len(P.lb);lp=highspy.HighsLp();lp.num_col_=n;lp.num_row_=len(P.ru);c=np.zeros(n);c[s.v if s.target is None else s.u]=1;c[s.e]=500.;lp.col_cost_=c
        lb=np.array(P.lb,float);ub=np.array(P.ub,float)
        if fixz is not None:
            for j,x in fixz.items(): lb[j]=ub[j]=x
        lp.col_lower_=lb;lp.col_upper_=ub;lp.row_lower_=np.array(P.rl);lp.row_upper_=np.array(P.ru)
        lp.a_matrix_.format_=highspy.MatrixFormat.kRowwise;lp.a_matrix_.start_=np.array(P.st);lp.a_matrix_.index_=np.array(P.ix);lp.a_matrix_.value_=np.array(P.vl)
        if not relax and fixz is None: lp.integrality_=[highspy.HighsVarType.kInteger if i else highspy.HighsVarType.kContinuous for i in P.it]
        h.passModel(lp);h.run();inf=h.getInfo();st=h.getModelStatus();s.h=h
        x=np.array(h.getSolution().col_value) if len(h.getSolution().col_value) else None;s.x=x
        ok=x is not None and st in (highspy.HighsModelStatus.kOptimal,highspy.HighsModelStatus.kTimeLimit) and inf.primal_solution_status==2
        val=float(x[s.v if s.target is None else s.u]+500*x[s.e]) if ok else np.inf
        bd=val if (relax or fixz is not None) else float(inf.mip_dual_bound)
        return val,bd
    def closing(s):   # first closing time (fraction of the segment) on every segment of the last solution
        c={}
        for (pk,f),j in s.zs.items():
            if s.x[j]>.5: c[pk]=min(c.get(pk,9.),f)
        return c
    def fixed(s,c):   # binaries set from closing times c (missing segment: closed iff an earlier segment of its path is)
        out={}
        for (pk,f),j in s.zs.items(): out[j]=1. if any(pk[:n] in c and (n<len(pk) or f>=c[pk]-1e-9) for n in range(1,len(pk)+1)) else 0.
        return out
    def show(s,every=1):
        for (pk,t,d,g,F,z) in s.rec:
            if t%every: continue
            print(pk,t,'z%d'%round(s.x[z]) if z is not None else '','d',' '.join('%d%d:%.2f'%(a,b,d[a,b]) for a in range(s.K) for b in range(a,s.K) if d[a,b]>0),'| F',' '.join('%d%d:%.2f'%(a,b,s.x[F[s.key(g,a,b)]]) for a in range(s.K) for b in range(a,s.K)))
def value(beta,m,tree,tl=60,gap=2e-3,**k):
    T=Tree(beta,m,tree,**k);return T.solve(tl,gap)
if __name__=='__main__':
    for b in (1.95,2.0,2.02,2.05):
        for n in (10,20,40):
            t=time.time();print('tiny star beta',b,'steps',n,'v %.4f bound %.4f'%value(b,[0.,1.],[((0,),(1,),1.05,n,[])]),'exact %.4f'%(1-np.sqrt(max(0,1-2/b))),'%.2fs'%(time.time()-t),flush=True)
