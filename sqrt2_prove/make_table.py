import sys;from mktab import *;from scipy.interpolate import RegularGridInterpolator
D=np.load(sys.argv[1]);ra,rz=int(sys.argv[3]),int(sys.argv[4]);eps=float(sys.argv[5])
ref=lambda x,r:np.unique(np.round(np.concatenate([np.linspace(x[i],x[i+1],r+1) for i in range(len(x)-1)]),7))
a,z=ref(D['a'],ra),ref(D['z'],rz);L=RegularGridInterpolator((D['a'],D['z']),D['L'])(np.stack(np.meshgrid(a,z,indexing='ij'),-1));p=np.interp(a,D['a'],D['p'])
L=L+eps*(a[-1]-a)[:,None];L[-1]=(1-a[-1])**2/2+1e-8;L=np.maximum.accumulate(L,1);write(sys.argv[2],a,z,p,L)
