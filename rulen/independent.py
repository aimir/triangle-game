# Independent re-implementation of model P + rule N for the five-play plan (written from the definitions in rulen.tex, shares no code with rsim.h).
# usage: python3 independent.py beta steps y y1 y2 r phi a mu
import sys
beta=float(sys.argv[1]);n=int(sys.argv[2]);y,y1,y2,r,phi,a,mu=map(float,sys.argv[3:])
name=['u','v','A1','A2','R','C','Phi'];m=[mu,mu,a/2,a/2,r,1-r-phi-a-2*mu,phi];N=7;I=range(N)
d=[[0.0]*N for _ in I];F=[[1.0]*N for _ in I]
g=lambda x:1-beta*x+beta/2*x*x
def rho(i,j):return max(0.0,1-beta*sum(m[k]*d[i][k]*d[k][j] for k in I))
def level(i):return sum(m[k]*d[i][k] for k in I)
def setF(i,j,v):F[i][j]=F[j][i]=max(0.0,v)
def step(pairs,dd):
    R=[[rho(i,j) for j in I] for i in I];Fb=[[F[i][j] if R[i][j]>0 else 0.0 for j in I] for i in I]
    T=lambda i,j:sum(m[k]*d[i][k]*Fb[k][j] for k in I)
    todo=[(i,j,max(0.0,1-T(i,j)-T(j,i)),T(i,j),T(j,i)) for i,j in pairs if Fb[i][j]>0]
    if not todo:return False
    for i,j,*_ in todo:
        d[i][j]+=dd
        if i!=j:d[j][i]+=dd
    R=[[rho(i,j) for j in I] for i in I]
    op=lambda i,j:F[i][j]>0 and R[i][j]>0
    cost=lambda i,j:m[i]*m[j]*R[i][j]*(0.5 if i==j else 1)
    for i,j,f,Tij,Tji in todo:
        c=beta*f*m[i]*m[j]*dd*(0.5 if i==j else 1)
        hi,lo=(i,j) if level(i)>=level(j) else (j,i)
        Tup=Tij if hi==i else Tji                       # T_hi(lo)
        U=sum(m[k]*F[lo][k]*R[lo][k] for k in I)
        need=min(max(0.0,U-g(level(lo)))*m[lo],beta*max(0.0,1-level(lo)-Tup)*m[i]*m[j]*dd)*(0.5 if i==j else 1)
        p=min(c,need)
        if p>0 and op(i,j):setF(i,j,F[i][j]-p/cost(i,j));c-=p
        while c>1e-30:                                   # water filling at hi
            ks=[k for k in I if op(hi,k)]
            if not ks:break
            q=max(F[hi][k] for k in ks);top=[k for k in ks if F[hi][k]>=q-1e-12];rest=[F[hi][k] for k in ks if F[hi][k]<q-1e-12]
            C=sum(cost(hi,k) for k in top);q2=max(rest) if rest else 0.0
            dq=min(q-q2,c/C)
            for k in top:setF(hi,k,q-dq)
            c-=dq*C
    return True
def report(t):
    R=lambda i,j:rho(i,j);Fb=lambda i,j:F[i][j] if rho(i,j)>0 else 0.0
    T=lambda i,j:sum(m[k]*d[i][k]*Fb(k,j) for k in I)
    print(t,'levels',' '.join('%s %.3f'%(name[i],level(i)) for i in I),'| F_RC %.4f F_CC %.4f F_CPhi %.4f F_vA1 %.4f | S_uv %.4f open share %.3f | worst U-g %.1e'%(Fb(4,5),Fb(5,5),Fb(5,6),Fb(1,2),T(0,1)+T(1,0),Fb(0,1)*rho(0,1),max(sum(m[k]*F[i][k]*rho(i,k) for k in I)-g(level(i)) for i in I)))
for t,pairs,dend in [('R x C ',[(4,5)],y/m[5]),('A x R ',[(2,4),(3,4)],y1/m[4]),('C x C ',[(5,5)],1.0/m[5]),('u x A1',[(0,2)],y2/m[2]),('v x A2',[(1,3)],y2/m[3])]:
    for s in range(n):
        if not step(pairs,dend/n):break
    report(t)
