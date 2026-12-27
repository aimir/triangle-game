> **Status.** Superseded for the exact model by `prove_P/D_proof.tex`, which proves (D) there by another route. The version without hypothesis (4)
> reduces to an explicit inequality with positive minimum in every numerical test (`red.py`, `dual.py`, `func.py`); it is not proved.
> It does **not** apply to the excess model: there hypothesis (1), the random thinning of the open set, fails as well (`excess/NOTES.md`).

# One-vertex lemma (OV): enough for S <= 1 in the continuous model.  Does not use (P).

STATUS: the implication (OV) => (D) => S<=1 is a hand proof, not refereed. (OV) itself is OPEN. All notation as in CLAIM.md, beta=2.

## Statement
Data: 0<T<=1; a symmetric W:[0,T]^2->[0,1]; functions d_t>=0 on a probability space (s), t in [0,T]; O_t(s) in [0,1] with O_0=1.
Put S_t = int_0^t W(t',t)dt' + int d_t O_t ds. Assume S_t<=1 and
 (1) dO_t/dt <= -2 d_t O_t - f_t, f_t>=0, int f_t ds = 2(1-S_t), O_t>=0;
 (2) int_B d_t <= sqrt|B| for all sets B;
 (3) int d_t <= 1 - int_0^T W(t,t')dt';
 (4) W(t,t') <= exp(-2 int d_t d_t' ds).
Claim: int_E 2(1-S_t)dt >= |E|^2 for every measurable E in [0,T].

## (OV) => (D)
Vertex j with plays t (= level of j), partner type r_t, d_t = density of r_t's Maker edges at time t, O_t = W_{j.}(t), W(t',t) = openness of
(r_t',r_t) at the later of the two times.
 S_t: T_j(r_t) = int_0^t W(t',t)dt', T_{r_t}(j) = int d_t O_t.
 (1): forced closures j-N(r_t) and free closures on the type of r_t; closures at j caused by plays elsewhere only make O smaller.
 (2): (D) for r_t.   (4): W_ab <= exp(-2 K_ab), and Maker densities only grow.
 (3): by (I1) x_{r_t} <= 1-sqrt(U_{r_t}). Put h(t') = openness of (r_t,r_t') at time t. The free closures at j, weighted by openness to r_t, have mass
      int 2(1-S_t')h(t')dt' <= U_{r_t}(t), and by (D) for j this is >= (int h)^2. Finally h(t') >= W(t,t') for t'>t, equality for t'<t.
 First violation: run the model with beta>2 (factor beta instead of 2 in all closures). All hypotheses (1)-(4) with constant 2 follow. If (D) with constant 1
 fails, take the first time T at which int_E beta(1-S) = |E|^2 for some vertex j and some weight E with |E|>0 (tiny |E| cannot be first, since S is bounded away from 1;
 weights in [0,1] reduce to sets, because Lam(e)-(int e)^2 is concave). Up to T (D) holds for all vertices, so (OV) gives int_E beta(1-S) >= (beta/2)|E|^2 > |E|^2.
 Then let beta -> 2, or use beta>2 directly (that is all the application needs).

## Identities
 c_t = int_0^t (1-W(t',t))dt', C+_t = int_t^T (1-W(t,t'))dt', xi_t=1-t, zeta=1-T, e_t=|E n [t,T]|, z_t = T-t-e_t, K_t=int_0^t c.
 (a) 1-S_t = xi_t + c_t - sig_t, sig_t=int d_t O_t.
 (b) |O_t| <= xi_t^2 - 2K_t. In particular int_0^T c <= zeta^2/2.
 (c) p_t = int d_t <= zeta + c_t + C+_t.
 (d) |E|^2/2 = int_E e_t dt, so the claim is int_E (c_t + zeta + z_t - sig_t) dt >= 0.
 (e) By (c): c_t+zeta+z_t-sig_t >= loss_t + (open part of later plays outside E) - (closed part of later plays in E), loss_t = p_t - sig_t.

## Known cases
 * E = [t0,T] or E an interval of plays: proved by hand (REDUCTION.md). In the notation above for E=[0,T]: Pi=int p <= T zeta+2C, C=int c<=min(zeta^2,T^2)/2, and
   Pi-(1-exp(-2Pi))/2 >= C.
 * E small compared with xi_t on E (many scales): sketch. Either 1-S_t is much larger than |E|, or p_t ~ xi_t and all later plays outside E are closed to r_t up to
   O(|E|). Then for t<t' in E with ratio rho=xi_t'/xi_t the pair (t,t') earns at least kappa + (1-exp(-2kappa)) + (1/rho-1), 2kappa=arcsin(rho), and needs 1.
   The minimum over rho is 1.317 (at rho=.811). To be written out.
 * Ties: E=[t0,1], W=1, d=0 (the star). Everything known suggests that the claim is strict away from it.
 * OPEN: E split into blocks of size comparable to xi.

## Numerics: onev4.py (finite version, ipopt). WARNING: it gets stuck in local optima (from random starts it misses the star). Constraint 'C' in that file is
   not justified; run with it switched off.

## Reformulation (exact) and where a proof stands
With c^Z_t = part of c_t coming from plays outside E, the claim is
 (*)  int_E (c^Z_t + xi_t - sig_t) dt >= int int_{t'<t, both in E} W(t',t).
Two pointwise bounds are available for xi_t - sig_t:
 (A) xi_t - sig_t >= (all later plays open to r_t) - c_t + loss_t.   Tight for the star.
 (B) xi_t - sig_t >= xi_t - N(O_t), N(O)=int_0^1 sqrt|{O>a}|da <= sqrt|O|, |O_t| <= xi_t^2-2K_t.  N is the norm dual to (2). Tight for partners that
     are complete stars on what is still open to j.
(A) alone pays every open pair at its earlier play, except for a deficit of at most c_t. (B) alone pays at the later play:
kappa (thinning) + gap (later plays outside E closed to r_t shrink O). A pair needs W, and W <= exp(-2 kappa).
In the small-set limit (B) alone suffices with margin .317. For the star (A) alone suffices. A proof needs a rule that splits each pair between
its two plays, depending on the level ratio q_t = sig_t/xi_t.
Facts for such a rule: partners with ratios q', q at levels xi' > xi can have kappa=0 only if q'^2 + (xi/xi')^2 q^2 <= 1.
Pairs inside E can be closed at negligible cost by direct edges between partners (then W=0 and the pair needs nothing in (*)).
Sharp test case: three blocks E0,E1,E2 with E0-E1 closed by direct edges and E1-E2 open.
