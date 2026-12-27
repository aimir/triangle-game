# hill-climb over the parameters of the forced-sequence Maker. usage: climb.py n beta "breaker args" seconds outfile [rounds] [nseeds] [mode]
import subprocess,random,sys,time,json,os
from concurrent.futures import ThreadPoolExecutor
n,beta,br,secs,out=int(sys.argv[1]),float(sys.argv[2]),sys.argv[3],float(sys.argv[4]),sys.argv[5]
rounds=sys.argv[6] if len(sys.argv)>6 else '1'; ns=int(sys.argv[7]) if len(sys.argv)>7 else 3; objk=int(sys.argv[8]) if len(sys.argv)>8 else 0
random.seed(hash((n,beta,br,int(time.time())))%2**31)
X0=1-(1-2/beta)**.5
R=dict(m=(1,8,1),nb=(.15,2.5,0),kf=(.05,1,0),c4=(0,3,0),mu=(1,30,1),s0=(0,25,1),set=(0,1,0),hi=(.2,.9,0),lo=(.1,.9,0),mar=(0,.8,0),kap=(.5,1,0),stopU=(.7,3,0),c1=(0,3,0),c2=(0,3,0),c3=(0,3,0),K=(1,50,1),lev=(.3,1,0),rr=(0,2,1),fin=(.2,3,0))
def ev(p):
    s=0;det=[]
    for sd in range(1,ns+1):
        a=['./sim2','n=%d'%n,'beta=%g'%beta,'mk=forced','obj=1','cp=9','sec=25','rounds='+rounds,'seed=%d'%sd]+br.split()+['%s=%g'%kv for kv in p.items()]
        o=subprocess.run(a,capture_output=True,text=True,cwd=os.path.dirname(os.path.abspath(__file__))).stdout.split()
        v=float(o[0])+(0 if objk==0 else .015*min(int(o[5]),20)) if objk<2 else float(o[4]);det.append((float(o[0]),int(o[1]),int(o[2]),float(o[3]),float(o[4]),int(o[5])));s+=min(v,3)
    return s/ns,det
def mut(p,sc):
    q=dict(p)
    for k in random.sample(list(R),random.choice([1,1,2,2,3,5])):
        lo,hi,i=R[k]
        if i: q[k]=random.randint(lo,hi) if hi<3 or random.random()<.3 else max(lo,min(hi,q[k]+random.choice([-2,-1,1,2])))
        else: q[k]=round(max(lo,min(hi,q[k]+random.gauss(0,sc*(hi-lo)))),3)
    if q['lo']>q['hi']: q['lo'],q['hi']=q['hi'],q['lo']
    return q
start=[dict(mu=10,m=2,nb=1.2,kf=.25,c4=0,s0=0,set=0,hi=X0,lo=X0-.1,mar=.25,kap=.8,stopU=1,c1=0,c2=2,c3=.5,K=15,lev=.75,rr=0,fin=1),dict(mu=1,kf=1,c4=0,s0=0,set=0,m=1,nb=.5,hi=X0-.03,lo=X0-.03,mar=.1,kap=.9,stopU=1,c1=1,c2=1,c3=1,K=8,lev=.75,rr=0,fin=1),dict(mu=1,kf=1,c4=0,s0=8,set=.5,m=1,nb=.7,hi=X0-.05,lo=X0-.1,mar=.25,kap=.97,stopU=1.5,c1=1,c2=1,c3=1,K=8,lev=.75,rr=0,fin=1),
 dict(mu=3,kf=.5,c4=1,s0=5,set=.3,m=4,nb=1,hi=X0-.05,lo=X0-.2,mar=.2,kap=.95,stopU=1,c1=1,c2=1,c3=1,K=12,lev=.55,rr=1,fin=2)]
if os.path.exists(out): start=[dict(dict(mu=1),**json.loads(l)['p']) for l in open(out)][-3:]+start
t0=time.time();pop=[]
with ThreadPoolExecutor(int(os.environ.get('J','3'))) as ex:
    pop=[(v,p,d) for (v,d),p in zip(ex.map(ev,start),start)];pop.sort(key=lambda t:-t[0]);cnt=len(start)
    while time.time()-t0<secs:
        c=[mut(random.choice(pop[:4])[1],random.choice([.05,.15,.3])) for _ in range(6)]
        for (v,d),p in zip(ex.map(ev,c),c): pop.append((v,p,d));cnt+=1
        pop.sort(key=lambda t:-t[0]);pop=pop[:8]
print(n,beta,br,'evals',cnt)
for v,p,d in pop[:3]: print('  %.4f'%v,d,json.dumps(p))
with open(out,'a') as f: f.write(json.dumps(dict(v=pop[0][0],n=n,beta=beta,br=br,p=pop[0][1],d=pop[0][2]))+'\n')
