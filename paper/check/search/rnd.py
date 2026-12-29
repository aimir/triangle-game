import sys,pickle;from greedy import *
def feas(z,nd):
    K,om,al,a1,ga,l=[round(float(v),nd) for v in z[:6]];u=10.**-nd
    if ga+2*a1>1:ga=round(1-2*a1,nd)
    K=max(K,al);f=lambda om:al-om-a1-cg*l>=1e-9 and al-om-cg*l-lam*(K-al)>=1e-9
    while not f(om) and om>0:om=round(om-u,nd)
    om=max(om,0.)
    while not f(om):al=round(al+u,nd);K=max(K,al)
    return [K,om,al,a1,ga,l]
if __name__=='__main__':
    cert=pickle.load(open(sys.argv[1],'rb'));nd=int(sys.argv[2]);PT=pts(40);out=[];L=[]
    nd0=nd
    for za,zb,z in cert:
        nd=nd0+int(z[1]>2.4)+int(z[1]>5);dz=4+int(z[1]>5);za,zb=round(za,dz),round(zb,dz);lib.setz(za,zb,Cp);A=feas(z[1:7],nd);B=feas(z[8:14],nd);y=ora(np.array(A+[0]+B+[0]),.1,m=200,fine=1)[0,0]
        y0=np.ceil(y*1e5)/1e5+(3e-4 if z[1]<4 else 5e-5 if z[1]<10 else 1e-5);c=(za,zb,np.array([y0]+A+[0]+B+[0]));out.append(c)
    SL=np.array([sl(c,PT) for c in out]);m=SL.max(0);print('lines',len(out),'min slack (relative)',m.min().round(5),PT[m.argmin()],'lines responsible',SL.argmax(0)[m<.0012].tolist()[:20])
    o=sorted(range(len(out)),key=lambda i:out[i][2][1])
    with open(sys.argv[3],'w') as F:
        for i in o:
            za,zb,z=out[i];nd=nd0+int(z[1]>2.4)+int(z[1]>5);dz=4+int(z[1]>5);F.write('%.5f  '%z[0]+' '.join('%.*f'%(nd,v) for v in z[1:7])+' %.*f   '%(dz,za)+' '.join('%.*f'%(nd,v) for v in z[8:14])+' %.*f\n'%(dz,zb))
