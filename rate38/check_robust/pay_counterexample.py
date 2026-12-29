# Lemma 3 / (H4) of robust.tex with E_i(j)=q/(2f), f = free claims of the TURN in which k_i j was claimed.
# The free claims of a turn may lie anywhere (rule of Theorem B:cal), so f has nothing to do with the level of k_i.
# Position (n=q^2/2):  star turns at other vertices z with 1-S = 1/(2M)..1/M (level of z = 1-1/M..1-1/(2M), fresh leaves; 1-S >= h holds).
#   For every play k_i j, j in G, there is one star turn, and ALL its f free claims are pairs k_i j', j' in G.  Its weight at k_i is f*(2/q^2)*q/(2f)=1/q.
#   Each of the K partners k_1..k_K of a gets delta*q Maker neighbours in G (random). Then a plays k_1..k_K first, and then a star on fresh vertices.
from fractions import Fraction as F
import math
k=1e-3; q=10**13; M=10**4; delta=F(1,4); K=q//(2*M)
tau=F(K,q)
g=2*delta/M                       # mass of G: room for at most delta*q*(q/M) claims of each k_i (f<=q/M), + delta q Maker edges (negligible)
E_G=delta                         # <E_i,1_G> = delta q turns * 1/q
print('stars needed: K*delta*q turns / (q/(2M)) turns per star = %.3g q stars, leaves = %.3g n (<=1)'%(float(K*delta*q/F(q,2*M))/q, float(K*delta*q/F(q,2*M))*q/(q*q/2)))
print('hypothesis in a star turn at level 1-u, u in [1/(2M),1/M]: 1-S=u >= u(1-u)/2 : True')
print('hypothesis in a play k_i j: S <= delta + (level of j) with level of j about 2*tau*delta/(g*q)... tiny: 1-S >= .7 >= 1/8')
print('(T6): hits %.4g q^2  <=  q sum <E_i,1_G> = %.4g q^2   (equality, e_h=0)'%(float(K*delta*q)/q**2,float(K*E_G*q)/q**2))
print('(T7): weight at k_i at levels <sigma is min(sigma,delta), the rest (delta-sigma)^+ <= 1-sigma: True, B empty, e_l = 2/q')
print('(T8): all pairs k_i k_i\' with a common neighbour are closed: total waste = K(K-1)/2 >= sum(1-exp(..)): True, e_v=0; expected common neighbours = %.3g'%float((delta*q)**2/(g*q*q/2)))
Delta=float(tau)**2+1/q           # waste only among k_1..k_K, plus the discretisation term x/q
L=2*float(tau*delta); R=math.sqrt(28*float(g)*(Delta+1/q))
print('Lemma 3: left %.3g, right %.3g (errors 0): ratio %.1f'%(L,R,L/R))
y=float(g)/2                      # b with C(b)=G (up to its few Maker neighbours): <phi>=g=2y
u=float(delta*q/(g*q*q/2))*K      # expected number of hits per point of G
c=float(g)*(1-math.exp(-u))
R4=math.sqrt(28*float(g)*(Delta+1e-6*y))+1e-3*y
print('(H4): y=%.3g, <c,phi> = <phi>(1-e^-%.2f) = %.3g, allowed (with e4=1e-6y, e4\'=1e-3y) %.3g: ratio %.1f'%(y,u,c,R4,c/R4))
print('with the cut-off weight min(q/(2f),1/(s(1-s))) the same position has <E_i,1_G> <= g*(max over s>=1/q..): claims at levels in [.01,.25] weigh at most 101*g = %.3g instead of .24, so (T6) fails and there is no contradiction'%(101*float(g)))

# Can the conclusion of Theorem 1 fail for numbers that agree with (T1)-(T8) as stated?  (y -> 0, M -> infinity, s=w/y, Delta=theta w^2 made by K=sqrt(theta) w q partners,
# all with <E_i,1_G>=delta, G=C(b), random hits: the share 1-e^-u of C(b) is hit, u=delta*sqrt(theta)*s.  Then <p,phi>=y e^-u, I=min(y, sqrt(2(1+c-theta))w).)
import numpy as np
s,t=np.meshgrid(np.linspace(.3,1,701),np.linspace(0,1,1001),indexing='ij'); d=.9
for c in (0,.25):
    v=s+np.exp(-d*np.sqrt(t)*s)-np.minimum(1,np.sqrt(2*np.maximum(0,1+c-t))*s)-.5
    i=np.unravel_index(v.argmin(),v.shape)
    print('area error %.2f w^2: smallest (1-S-h(y))/y = %.3f at w=%.2f y, Delta=%.2f w^2 (Theorem 1 claims >= .017)'%(c,v[i],s[i],t[i]))
