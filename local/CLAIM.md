# The local Breaker and a clean form of the sqrt(2) question (fluid model)

Units: beta = q^2/n. Vertex types i with masses m_i (sum 1). Symmetric kernels:
- d_ij >= 0: Maker density. A vertex of type i has  m_j d_ij q  Maker neighbours of type j. Level x_i = sum_k m_k d_ik.
- W_ij in [0,1]: fraction of (i,j)-pairs still unclaimed. U_i = sum_k m_k W_ik.
- T_i(j) = sum_k m_k d_ik W_kj  (= |N(i) n U_j|/q),   S_ij = T_i(j) + T_j(i) (threats made by playing ij; Maker wins if > 1).

**Local Breaker:** all free claims after a play of type (i,j) go to pairs of the same type (i,j). Then, when d_ij grows by dd,
    W_ij decreases by beta (1-S_ij) dd                                  (free claims)
    W_jk decreases by beta m_i d_ik W_jk dd,  W_ik by beta m_j d_jk W_ik dd  for all k   (forced claims)
i.e. W = exp(-beta K) F with K = d*d (m-weighted product), dF_ij = -beta (1-S_ij) exp(beta K_ij) dd_ij.
Maker may only increase d_ij while W_ij > 0. Start: d = 0, W = 1.

**CLAIM (beta = 2).** S_ij <= 1 at all times for every pair with W_ij > 0.

Easy facts at beta = 2:
- (I1) U_i <= (1-x_i)^2: a play (i,j) closes at i at rate 2(1-S_ij) + 2T_j(i) = 2(1-T_i(j)) >= 2(1-x_i) per unit level.
- (Red) If T_i(j) <= sqrt(U_j) then S_ij <= sqrt(U_j) + x_j <= 1. So it is enough to prove, for open pairs,
      (L)  T_i(j)^2 <= U_j.
Numerically (random restarts + local search over schedules, up to 5 types and 6 phases):
- the best Maker schedule is the plain star, value exactly 0; with both threat terms >= 0.1, S never gets to 1 at all;
- (L) holds, sup = 1 only for the finished star; with x_i <= X the sup of T_i(j)/sqrt(U_j) is sqrt(X/(2-X)) (= star) for X = .3,.5,.7,.85;
- stronger: x_i(A)^2 <= |A| for every set A of types (x_i(A) = sum over k in A of m_k d_ik);
- stronger: T_i(j)^2/U_j + T_j(i)^2/U_i <= 1 for open pairs; also T_i(j)^2/U_j + T_j(i)^2 <= 1.
FALSE candidates: S + sqrt(|U_i n U_j|) <= 1;  a/sqrt(U_j)+b/sqrt(U_i) <= 1;  T_j(i) <= sqrt(U_j + |U_i \ U_j|) - sqrt(U_j).
Tools: ode.cpp / ode2.cpp (attack search), lem.cpp (tests a functional, see MODE).


**Correction.** `S + sqrt(|U_i n U_j|) <= 1` and `a/sqrt(U_j)+b/sqrt(U_i) <= 1` were listed above as false. Those verdicts came from too coarse Euler steps. The first one holds in all RK2 runs. See REDUCTION.md.

**Correction to the correction.** `S + sqrt(|U_i n U_j|) <= 1` is false after all: a five-type example has S + sqrt(u) - 1 = 9.07e-8 with a fourth-order integrator, unchanged from 500 to 8000 steps per play. See the warnings in REDUCTION.md and `check_P_false.cpp`. The status of `a/sqrt(U_j)+b/sqrt(U_i) <= 1` was not rechecked.
