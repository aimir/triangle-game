# Exact right-hand side of the fluid model (beta=2), RK4, numpy.  State: delta (K,K), W (K,K).
import numpy as np
class Model:
    def __init__(s,m):
        s.m=np.array(m,float);K=len(m);s.K=K;s.d=np.zeros((K,K));s.W=np.ones((K,K));s.maxS=0;s.minF=9
    def S(s,i,j,d=None,W=None):
        d=s.d if d is None else d;W=s.W if W is None else W
        return (s.m*d[i])@W[:,j]+(s.m*d[j])@W[:,i]
    def dW(s,i,j,d,W):
        g=np.zeros_like(W);m=s.m
        def add(a,b,x): 
            g[a,b]-=x
            if a!=b: g[b,a]-=x
        for k in range(s.K):
            if i==j: add(i,k,(2 if k==i else 1)*2*m[i]*d[i,k]*W[i,k])
            else:
                add(j,k,(2 if k==j else 1)*2*m[i]*d[i,k]*W[j,k])
                add(i,k,(2 if k==i else 1)*2*m[j]*d[j,k]*W[i,k])
        add(i,j,2*(1-s.S(i,j,d,W)));return g
    def play(s,i,j,amount,n=2000):
        """raise delta_ij by amount in n RK4 steps; stops if W_ij would become <=0; returns the amount done"""
        h=amount/n;E=np.zeros_like(s.W);E[i,j]=E[j,i]=1;done=0
        for _ in range(n):
            s.maxS=max(s.maxS,s.S(i,j))
            k1=s.dW(i,j,s.d,s.W);k2=s.dW(i,j,s.d+h/2*E,s.W+h/2*k1);k3=s.dW(i,j,s.d+h/2*E,s.W+h/2*k2);k4=s.dW(i,j,s.d+h*E,s.W+h*k3)
            W=s.W+h/6*(k1+2*k2+2*k3+k4)
            if W[i,j]<=0: break
            s.W=W;s.d=s.d+h*E;done+=h
        return done
    def x(s): return s.d@s.m
    def P(s,j,k):
        T=(s.m*s.d[j])@s.W[:,k];x=s.x()[k];u=(s.m*s.W[j])@s.W[k];return T+x+np.sqrt(u),T,x,u
