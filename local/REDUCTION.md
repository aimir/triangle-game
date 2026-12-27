# Fluid model, beta=2: (P) for all open pairs => (D*) => S<=1

Notation as in CLAIM.md. All statements are about the *fluid* pure-local Breaker, not the real game.

(P)  For every open pair (j,k):  T_j(k) + x_k + sqrt(u_jk) <= 1,  u_jk = |U_j cap U_k| = sum_r m_r W_rj W_rk.   STATUS: FALSE (see below).

(D*) Let i have plays t in [0,l] (t = level of i), partner type r_t, S_t = S(i,r_t) at time t. For every weight e:[0,l]->[0,1]:
     Lam(e) := 2 int e_t (1-S_t) dt >= (int e)^2.
     (Lam(e) is the free closure at i on the partners, so x_i(A)^2 <= |A| for every set A follows; this is (D) of sqrt2_prove/fluid_claim.tex,
     and (D) => (L) => S<=1 is proved there.)

Proof of (P) => (D*). Assume S_t <= 1-eps on [0,l] and (P) for (r_t,i) at time t.
 w(t,t') = openness of (r_t,r_t') at the later of the two times. T_i(r_t)(t) = int_{t'<t} w(t',t)dt'.
 (P) for j=r_t,k=i:  1-S_t >= int_{t'<t}(1-w(t',t))dt' + sqrt(u_t).                                             (1)
 For t fixed let e'_{t'} = e_{t'} w(t,t') 1_{t'>t}. Free closures at (i,k) after t are at most W_ik(t), and w(t,t')<=W_{r_t r_t'}(t), so
 Lam(e') <= sum_k m_k W_{r_t k}(t) W_ik(t) = u_t.                                                                (2)
 Let q = inf_e sqrt(Lam(e))/int e.  q>0 because Lam(e) >= 2 eps int e >= 2 eps (int e)^2.
 By (2) sqrt(u_t) >= q int e'. Insert in (1):
 Lam(e) >= 2 int e_t [ int_{t'<t} e_{t'}(1-w) + q int_{t'>t} e_{t'} w ] dt >= min(1,q) (int e)^2.
 So q^2 >= min(1,q), hence q>=1.  QED

WARNINGS
* (P) IS FALSE. Counterexample (prove_P/verify_cex.py, reproduced with separate code in local/check_P_false.cpp): eps=1e-3, eta=12eps,
  p=2 eta eps+2 eps^2; A and B (mass p) star R to level 1-eta, then a tiny j plays A to level eps and a tiny k plays B to level eps.
  Then W_jk=1, T_j(k)=x_k=eps and (P)-1 = 9.07e-8. A second one has (P)-1 = 1.7e-4. In both, S <= .982-.988, so S<=1 is not refuted.
  The implication (P) => (D*) above is still correct but has a false premise. If (P) held up to an error c for every schedule, the
  same argument would give q >= 1-2c; no bound on the error is known.
* S+sqrt(u)<=1 is false as well: the first example has S+sqrt(u)-1 = 9.07e-8. So CLAIM.md's original entry was right, and its Correction is wrong
  on this point, although the coarse-step violations it was based on were artefacts.
* relax7.py/relax8.py: the "-1.4" was a local optimum. a=b=0.93 is feasible there (tiny hosts, late plays), so that relaxation proves nothing.
* relax4/relax6 goal 1 (negative slack) needs x_l+T_i(l)<=1 as input and rests on local NLP solves only.

# Work on (P), written before the counterexample (the numerical suprema below missed it)

Symmetric form. a_jk = x_j - T_j(k) (level of j that is closed to k), b_jk = x_k - T_k(j). (P) for (j,k) and (k,j) together:
  x_j + x_k + sqrt(u_jk) <= 1 + min(a_jk, b_jk).
* Trivial case (proved): if a_jk >= x_k then T_j(k)+x_k+sqrt(u) <= x_j+sqrt(U_j) <= 1.
* Exact ties: (i) j and k star the same set to level b, j goes on; (ii) to second order: all partners of j and of k are complete stars, x_j=x_k.
  In (ii) the slack is about 8x^3 per unit of u.
* Numerics (bar.cpp MODE 57/58, RK2, up to 8 types, 10 plays, masses down to 1e-4): sup of (P)-1 is 0; sup of ((P)-1)/(T_j(k) x_k) about -1.4e-4,
  reached near tie (i). The barrier version (dPhi<=C(1-Phi) for N) FAILS for every C with five types, so a pointwise derivative argument cannot work.
* Static form. With C=1-W, o=|C_j cap C_k|, m=min(a,b), (P) is equivalent to
  o <= 2x_j x_k + 2m(1-x_j-x_k) + m^2 + <d_j,(1-w)d_j> + <d_k,(1-w)d_k> + passive closures at j and k.
  Closure accounting gives 1-W <= 2 delta + 2 delta^2 entrywise. If W is replaced by this first-order expression everywhere, the inequality becomes
  <f,(delta+delta^2) f> + x_j x_k >= 0,  f = d_j - d_k (rows of delta), up to terms of higher order.
  delta^2 is PSD; delta is not, but delta+delta^2 >= -1/4. OPEN: saturation terms, and the time at which w is evaluated.

# One-vertex problem (attempt to get (D*) without (P)); onev.py, onev2.py, onev3.py, local NLP solves, c=0
Constraints used: total closure <=1, x_r<=1-(final i-level open to r), forced<=U(1-exp(-P/U)) from every start time, sigma<=1-x_i.
* All plays in E: holds. For contiguous blocks E there is a proof by hand:
  total version f(th)=2l-th-1+exp(-2l+2th), th in [max(0,2l-1), l^2]; f>=l^2 (f convex; use l-l^2>=.1534 for .188<=l<=.812 and exp(-(1-l))>=l).
  Caution: this uses (D*) for the weights w(t,.), so it is not a closed induction.
* General E: these constraints allow Lam(e) about 0.957 x^2 (two small blocks separated by a star). Missing: cross pressure between blocks, kappa>=pi/4 by (D).
