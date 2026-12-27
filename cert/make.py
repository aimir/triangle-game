import numpy as np
z=np.load('/home/user/triangle-game/fluid/d1.npz'); print('M',z['M'][:3],z['M'][-1])
rho=[round(float(x),3) for x in z['rho']]; e=[round(float(x)-0.00003,5) for x in z['e']]
open('/home/user/triangle-game/cert/cert.txt','w').write('\n'.join('%d %s %s'%(i,rho[i],e[i]) for i in range(25))+'\n')
