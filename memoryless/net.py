"""Fit a memoryless rule F = F*(m,D) in model P0 for any number of types.
Condition at every reachable D, for every open pair ab:  c_ab := -(dV/dd_ab)/(m_a m_b) <= beta (1-S_ab),  V = sum of open mass.
F = relu(1-(g(D)-g(0))), g a message-passing net with nonnegative weights (so F is monotone in every density).
usage: net.py beta K minutes out.pkl [init.pkl]      NUMERICAL search, no proof."""
import sys,time,pickle,functools,numpy as np,jax,jax.numpy as jnp,optax
jax.config.update('jax_enable_x64',True)
H=16;LAY=3
sp=jax.nn.softplus
def act(z):                       # half convex, half concave increasing functions
    p,q=jnp.split(z,2,-1);return jnp.concatenate([sp(p*3)/3,-sp(-q*3)/3],-1)
def dense(P,x): return x@sp(P['w'])*P['s']+P['b']
def init(key,sizes):
    out=[]
    for a,b in sizes:
        key,k1,k2=jax.random.split(key,3)
        out.append(dict(w=jax.random.normal(k1,(a,b))*.7-1.,b=jax.random.normal(k2,(b,))*.5,s=jnp.array(1./np.sqrt(a))))
    return key,out
def mlp(P,x):
    for L in P[:-1]: x=act(dense(L,x))
    return dense(P[-1],x)
def make(key):
    p={}
    key,p['n0']=init(key,[(1,H),(H,H)])
    for l in range(LAY):
        key,p['psi%d'%l]=init(key,[(1+2*H,2*H),(2*H,H)]);key,p['phi%d'%l]=init(key,[(1+2*H,2*H),(2*H,H)])
    key,p['e']=init(key,[(2+2*H,2*H),(2*H,H),(H,1)])
    p['gain']=jnp.array(-1.);p['pair']=jnp.array(0.5)
    return p
def g(p,m,D):
    K=m.shape[0];x=(D@m)[:,None];h=mlp(p['n0'],x)
    def pairf(h): return jnp.concatenate([jnp.broadcast_to(h[:,None],(K,K,H)),jnp.broadcast_to(h[None],(K,K,H))],-1)
    for l in range(LAY):
        msg=mlp(p['psi%d'%l],jnp.concatenate([D[...,None],pairf(h)],-1))
        h=mlp(p['phi%d'%l],jnp.concatenate([x,h,jnp.einsum('j,ijk->ik',m,msg)],-1))
    Kij=(D*m)@D
    e=mlp(p['e'],jnp.concatenate([D[...,None],Kij[...,None],pairf(h)],-1))[...,0]
    return sp(p['gain'])*(e+e.T)+sp(p['pair'])*D
def Fs(p,m,D): return jax.nn.relu(1-(g(p,m,D)-g(p,m,jnp.zeros_like(D))))
def parts(p,m,D):
    F,vj=jax.vjp(lambda D:Fs(p,m,D),D)
    G=vj(jnp.outer(m,m)*.5)[0]
    c=-(G+G.T)/jnp.outer(m,m)
    A=(D*m)@F;S=A+A.T
    return F,c,S
def viol(p,m,D,beta):
    F,c,S=parts(p,m,D);return c-beta*(1-S),F
def loss(p,ms,Ds,beta):
    v,F=jax.vmap(lambda m,D:viol(p,m,D,beta))(ms,Ds)
    r=jax.nn.relu(v+.003)*jnp.minimum(1.,F/.02)
    q=r.reshape(r.shape[0],-1).max(1)
    return (r**2).mean()*4+(q**2).mean()+jnp.sort(q)[-max(1,q.shape[0]//50):].mean()**2
@functools.partial(jax.jit,static_argnums=(1,2,3))
def sample(p,B,K,plays,key,beta):
    """random masses, random schedules of plays of open pairs; returns all states after each play (and a point inside the play)"""
    k0,k1,k2,k3,key=jax.random.split(key,5)
    s=jax.random.choice(k0,jnp.array([.3,1.,2.5]),(B,1))
    m=jnp.exp(s*jax.random.normal(k1,(B,K)));m=m/m.sum(1,keepdims=True)*(1-.002*K)+.002
    f=jax.vmap(lambda m,D:Fs(p,m,D))
    def play(carry,key):
        D=carry;a1,a2,a3,a4,a5=jax.random.split(key,5)
        F=f(m,D)
        # choose an open pair; prefer partners of larger mass half of the time
        lg=jnp.where(F>1e-3,0.,-1e9)+jax.random.bernoulli(a5,.5,(B,1,1))*jnp.log(m[:,None,:]*m[:,:,None])
        id_=jax.random.categorical(a1,lg.reshape(B,-1));i,j=id_//K,id_%K
        E=jnp.zeros((B,K,K)).at[jnp.arange(B),i,j].set(1.);E=jnp.maximum(E,jnp.swapaxes(E,1,2))
        op=F[jnp.arange(B),i,j]>1e-3
        lo=jnp.zeros(B);hi=jnp.full(B,6.)
        def cl(t):
            D2=D+t[:,None,None]*E;F2=f(m,D2);A=jnp.einsum('bij,bj,bjk->bik',D2,m,F2);S=A+jnp.swapaxes(A,1,2)
            return (F2[jnp.arange(B),i,j]<=1e-3)|(S[jnp.arange(B),i,j]>=1)
        def body(_,lh):
            lo,hi=lh;mid=.5*(lo+hi);c=cl(mid);return jnp.where(c,lo,mid),jnp.where(c,mid,hi)
        lo,hi=jax.lax.fori_loop(0,14,body,(lo,hi))
        u=jax.random.uniform(a2,(B,));full=jax.random.bernoulli(a3,.35,(B,))
        t=jnp.where(full,lo,lo*u)*op
        t2=lo*jax.random.uniform(a4,(B,))*op
        return D+t[:,None,None]*E,(D+t[:,None,None]*E,D+t2[:,None,None]*E)
    D,(X,Y)=jax.lax.scan(play,jnp.zeros((B,K,K)),jax.random.split(k2,plays))
    al=jnp.concatenate([X,Y],0).reshape(-1,K,K);mm=jnp.tile(m,(2*plays,1))
    return mm,al,key
@jax.jit
def rate(p,ms,Ds,beta):
    v,F=jax.vmap(lambda m,D:viol(p,m,D,beta))(ms,Ds)
    return jnp.where(F>1e-3,v,-9.).reshape(v.shape[0],-1).max(1)
if __name__=='__main__':
    beta=float(sys.argv[1]);K=int(sys.argv[2]);T=float(sys.argv[3])*60;out=sys.argv[4]
    p=make(jax.random.PRNGKey(0))
    if len(sys.argv)>5: p=pickle.load(open(sys.argv[5],'rb'))
    opt=optax.chain(optax.clip_by_global_norm(1.),optax.adam(optax.exponential_decay(3e-3,1500,.6,end_value=1e-4)));st=opt.init(p)
    @jax.jit
    def step(p,st,ms,Ds,beta):
        l,gr=jax.value_and_grad(loss)(p,ms,Ds,beta);up,st=opt.update(gr,st);return optax.apply_updates(p,up),st,l
    key=jax.random.PRNGKey(int(time.time()));t0=time.time();it=0;hard=None;last=0
    while time.time()-t0<T:
        ms,Ds,key=sample(p,192,K,7,key,beta)
        r=np.array(rate(p,ms,Ds,beta));o=np.argsort(-r)
        pick=np.concatenate([o[:96],np.random.default_rng(it).integers(0,len(r),160)])
        a,b=ms[pick],Ds[pick]
        if hard is not None:
            rh=np.array(rate(p,hard[0],hard[1],beta));oh=np.argsort(-rh)[:128]
            a=jnp.concatenate([a,hard[0][oh]]);b=jnp.concatenate([b,hard[1][oh]])
            pool=(jnp.concatenate([hard[0][np.argsort(-rh)[:900]],ms[o[:60]]]),jnp.concatenate([hard[1][np.argsort(-rh)[:900]],Ds[o[:60]]]))
            hard=(pool[0][-960:],pool[1][-960:])
        else: hard=(jnp.tile(ms[o[:96]],(10,1)),jnp.tile(Ds[o[:96]],(10,1,1)))
        for _ in range(4): p,st,l=step(p,st,a,b,beta)
        it+=1
        if time.time()-last>max(30,T/12):
            last=time.time();print('%.0fs it %d loss %.2e | violation in fresh random states: mean+ %.4f  99%% %.4f  max %.4f'%(last-t0,it,l,np.maximum(r,0).mean(),np.quantile(r,.99),r.max()),flush=True)
            pickle.dump(jax.tree_util.tree_map(np.array,p),open(out,'wb'))
    pickle.dump(jax.tree_util.tree_map(np.array,p),open(out,'wb'))
