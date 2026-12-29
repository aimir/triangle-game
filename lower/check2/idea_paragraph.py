# The idea paragraph says: a vertex with lead A after o(q) turns wins the star for q up to sqrt(2n)-3/2+A-o(1).
# Test: Maker plays a pure star from the empty board, Breaker answers the threats and puts EVERYTHING else at the centre.
# Then the lead z(x)=d-c/q of the centre becomes large after o(q) turns, but Psi(x)/q=z-d^2/(2q) stays about 0.
for q in (10**3,10**4,10**6,10**8):
    i=round(q**(2/3)); c=i*q-i*(i-1)//2
    z=i-c/q; psi=(q*z-i*i/2)/q
    # smallest n for which Maker's plain star wins from here: open pairs needed at x = u(u+1)/2+1 with u=q+1-i
    u=q+1-i; n=1+i+c+u*(u+1)//2+1
    print("q=%d: after %d turns (%.3f q) the centre has lead %.2f, Psi/q=%.5f; plain star needs n >= q^2/2+%.4f q (3/2 for the empty board)"%(q,i,i/q,z,psi,(n-q*q/2)/q))
