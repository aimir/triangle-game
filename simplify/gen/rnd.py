import sys;from cov import *;from lloyd import pts
d=json.load(open(sys.argv[1]));nd=int(sys.argv[2]);PT=pts(d['e0'],18.);out=[]
def feas(z): # enforce the linear conditions after rounding (row a / b): z=(K,om,al,a1,ga,l,s)
    K,om,al,a1,ga,l,s=[round(float(v),nd) for v in z];u=10.**-nd
    if ga+2*a1>1:ga=round(1-2*a1,nd)
    K=max(K,al);f=lambda om:al-om-a1-cg*(l+s)>=0 and al-om-cg*(l+s)-lam*(K-al)>=0
    while not f(om) and om>0:om=round(om-u,nd)
    if not f(om):om=0.
    while not f(om):al=round(al+u,nd);K=max(K,al)
    return [K,om,al,a1,ga,l,s]
for z,ta,tp in d['cert']:
    k=kap(ta,tp);za=feas(z[1:8])+feas(z[8:15]);R=ora(np.array(za),k,m=200,fine=1);y0=max(0,R[0,0]);R0=ora(np.array(z[1:15]),k,m=200,fine=1)[0,0]
    y1=np.ceil(y0*1e4+1)/1e4;out.append([[y1]+za,ta,tp]);print("tau",ta,tp,"y0 stored %.5f true %.5f rounded %.5f"%(z[0],R0,y0),za)
SL=np.array([slack(np.array(a),b,c,PT) for a,b,c in out]);m=SL.max(0);print("cover %.5f at"%m.min(),PT[m.argmin()],"per cert min",[round(float(m[SL.argmax(0)==i].min()),4) if (SL.argmax(0)==i).any() else None for i in range(len(out))])
json.dump(dict(lam=lam,e0=d['e0'],cert=out),open(sys.argv[3],'w'))
