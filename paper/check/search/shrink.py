import sys,pickle;from greedy import *
TH=float(os.environ.get("TH",".002"))
def owned(SL,i): # points only covered by i
    o=np.delete(SL,i,0).max(0);return np.where((SL[i]>=TH)&(o<TH))[0]
if __name__=='__main__':
    inp,out,T=sys.argv[1],sys.argv[2],float(sys.argv[3]);PT=pts(int(sys.argv[4]));U=u(PT);t0=time.time();rng=np.random.default_rng(int(time.time()))
    cert=pickle.load(open(inp,'rb'));SL=np.array([sl(c,PT) for c in cert]);print('start',len(cert),'uncovered',(SL.max(0)<TH).sum(),flush=True)
    def pert(c):
        e=np.exp(rng.normal(0,.12,2));return min(c[0]*e[0],.4),min(c[1]*e[1],.4)
    it=0
    with Pool(4) as pool:
        while time.time()-t0<T:
            it+=1;unc=np.where(SL.max(0)<TH)[0]
            if len(unc)==0:
                while True: # drop redundant lines
                    k=[i for i in range(len(cert)) if len(owned(SL,i))==0]
                    if not k:break
                    cert.pop(k[0]);SL=np.delete(SL,k[0],0)
                pickle.dump(cert,open(out,'wb'));keep=(list(cert),SL.copy());tries=0
                print(it,'%.0fs'%(time.time()-t0),'lines',len(cert),'min',SL.max(0).min().round(4),flush=True)
                n=[len(owned(SL,i)) for i in range(len(cert))];p=1/np.array(n)**1.5;i=rng.choice(len(cert),p=p/p.sum());cert.pop(i);SL=np.delete(SL,i,0);continue
            tries+=1
            if tries>14:cert,SL=list(keep[0]),keep[1].copy();SL[0]+=0;n=[len(owned(SL,i)) for i in range(len(cert))];p=1/np.array(n)**1.5;i=rng.choice(len(cert),p=p/p.sum());cert.pop(i);SL=np.delete(SL,i,0);tries=0;continue
            a=unc[rng.integers(len(unc))];J=[];I=[]
            d=SL[:,a];near=np.argsort(-d)[:4]
            for j in near:
                own=owned(SL,j);ex=unc[np.argsort(((U[unc]-U[a])**2).sum(1))][:rng.integers(1,1+max(1,len(unc)))]
                S=np.r_[own,ex];
                if len(S)>90:S=np.r_[rng.permutation(own)[:60],ex[:30]]
                J.append((PT[S],*pert(cert[j]),3));I.append(j)
            R=pool.map(job,J);base=(SL.max(0)<TH).sum();bs=np.minimum(SL.max(0)-TH,0).sum();cand=None
            for j,c in zip(I,R):
                if c is None:continue
                s=sl(c,PT);S2=SL.copy();S2[j]=s;m=S2.max(0);v=np.minimum(m-TH,0).sum()
                if v>bs+1e-9 and (cand is None or v>cand[0]):cand=(v,j,c,s)
            if cand:_,j,c,s=cand;cert[j]=c;SL[j]=s
