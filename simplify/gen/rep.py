import sys;from cov import *;from lloyd import pts
d=json.load(open(sys.argv[1]));PT=pts(d['e0']);SL=np.array([slack(np.array(a),b,c,PT) for a,b,c in d['cert']]);m=SL.max(0);asg=SL.argmax(0)
print(len(PT),"min rel slack %.4f"%m.min())
for i,(z,ta,tp) in enumerate(d['cert']):
    Q=PT[asg==i]
    if len(Q):print(i,"n",len(Q),"x %.3f-%.3f y %.3f-%.3f"%(Q[:,0].min(),Q[:,0].max(),Q[:,1].min(),Q[:,1].max()),"min %.4f"%m[asg==i].min(),"tau %.3f %.3f"%(ta,tp),np.round(z,2).tolist())
for j in np.argsort(m)[:12]:print(PT[j],round(m[j],4),asg[j],end='; ')
print()
