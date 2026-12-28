# Blind check of Part II (transfer from the group model to the board)

Method: the statements were read with all proofs removed. For every statement a test and an own proof were made first; only then the printed proof was opened. Labels: MY PROOF AGREES / MY PROOF DIFFERS BUT STATEMENT TRUE / FALSE / GAP / COULD NOT PROVE.

Status: complete. Part A: own proofs (written first). Part B: comparison with the printed proofs. Part C: what a proof needs and the text does not say. Part D: dependency graph. Part E: table and result.

## A. Own proofs, written before any printed proof was opened

Notation as in the text. "Units" of a turn t: f_t units of mass 1.

### A1. Calibration theorem
Test. Two turns of the same class can have f_t that differ by a factor 1 + 3/(eta j). So a proof that simply compares the claims of a turn with Maker's next play of the same class gives 3/(eta j) A_F in (C1), not 24/j. The constant 24 needs either (C2) first and care, or a comparison by units. This is the point to look at in the printed proof.

Proof by units. Fix a class. Number the units of the class by u in (0,U]; the units of turn t carry the play e_t, and also the f_t claims of turn t in some order. Since f_t <= q, unit u+q belongs to a later turn of the class than unit u. So e(u+q) is open when claim u is chosen. Let a_F(u), b_F(u) be the integrals of F over the claims and over Maker's units. eps = 1/(jq). Breaker takes the f_t open pairs with the smallest phi(e) = sum_F w_F Y'_F F_t(e), where Y'_F = exp(eps(a_F - b_F) - penalties), all evaluated at what is known in turn t. Hence sum_F w_F Y'_F [F(claim u) - F_t(e(u+q))] <= 0. Let Y_F(u) = exp(eps(a_F(u) - b_F(u+q)) - (eps c/j)(absolute masses) - eps(variation part)). Y'/Y differs from 1 by at most 5/j, since at most 2q units of a and b, and at most 2q of the variation part, lie between. So with c=5 the sum of w_F Y_F(u) does not increase. The replacement of F_t(e(u+q)) by its value at the turn of play costs the variation of F on the interval between; a given turn lies in the intervals of at most q units, so this is at most q V_F per class. Start value <= e^{1/j}. The last q claims have no partner, cost <= 2q. This is absorbed by ln 2 - 1/j >= 2/j. Sum over j classes: j^2 q ln(2/w) + (5/j) A_F + j q V_F. This is (C1) with room.
(C2): g_t f_t = n/q, and g_t differs by at most C_0/j inside a class; so error <= C_0 (C1 error) + (C_0/j) A_F. True.

(B) and (R): j^2 q n ln n and 2j q n q/ln^2 n are at most C n^2/j; j^2 q ln^3 n and 2 j q n^0.42 are o(n). True.

### A2. Degrees and sets
Turns: every turn has >= eta q/2 free claims, so at most n^2/(eta q)+1 = nq/(eta beta_n)+1 turns. Degree: test 1[x in e], V=0: (1+24/j) n >= (1-24/j)(eta q/2) deg - o(n), so deg <= (2+o(1)) q/(eta beta'). A_F <= (2+o(1)) n. (b): test (1_{XxY}+1_{YxX})/2, weight n^{-3(|X|+|Y|)}: e(X,Y) <= (2+o(1))|X||Y|/(eta q) + (C j^2 ln n)(|X|+|Y|). True with room.

### A3. Loads
Cost of a service: K = {k: |N(k) cap P| >= Theta}; Theta|K| <= e(K,P) <= 5|K||P|/(eta q) + (|K|+|P|)ln^2 n; for |P| <= 3q this gives |K| <= 2|P|/ln^3 n. So one turn costs <= 2 Gamma/ln^3 n = rho q/8.
Pairs at x in step (6): own service <= 6q/ln^3 n; services of other k with |N(x) cap P(k)| >= Theta: every such k has load >= Theta and the loads served sum to <= Gamma, so at most Gamma/Theta = rho q/(16 ln^2 n) of them. Sum <= q/ln^2 n.
Loads <= 2l: suppose turn t_1 is the first with a load > 2l left at x_1. Then the service stopped, and x_1 with the served vertices is a set B_1 with load sum >= Gamma - 3q >= Gamma/2 and average > 2l. Go back one turn: the members of B_i that were not served there have load sum >= Sum_i - 5q, average >= M_i - 5q/|B_i| = M_i(1 - 5q/Sum_i) > l. So the service stopped there too; adding its served set (their loads are not smaller) gives B_{i+1} with Sum_{i+1} >= Sum_i + Gamma/2 and M_{i+1} >= M_i(1 - 10q/(i Gamma)). The product over i <= Cn stays >= 1 - C/ln^2 n. At turn 0 the load sum is <= 5q < Gamma/2, contradiction. (Induction over the turns is needed because the bound 3q for one load uses (a) for the earlier turns.)
(b) N(k) grows by <= 1; pairs of steps (0)-(5) at x: if x was served, at most Theta of them are in N(k); if not, there are <= 2l of them; step (6): <= q/ln^2 n. (c) direct from the definition of the load; O^u only shrinks. Services take disjoint loads >= l, so <= n/l. True.

### A4. Fast partners
In a window of <= 2 delta nq+2 turns at most (4+o(1)) delta^{2/3} n vertices have >= sigma_n q plays. Plays at x with sigma_x < sigma_n: <= sigma_n q. A later play at x takes either rho q/20 fast pairs at x (at most C delta^{2/3} q such plays) or all of them. In the second case, for the next play xk at x: after the earlier play xk was open and not fast, so k had < theta_n q plays; if k has > 2 theta_n q before the next play, then in between there were >= theta_n q plays at k with xk fast and open, each of which took rho q/20 other fast pairs at k, together c delta^{1/4} n > C delta^{2/3} n. Contradiction. So <= (1+o(1)) sigma_n q. True.

### A5. Neighbourhoods look like D~
Test for signs e_k and numbers t(k),t'(k): F_T(k,y) = e_k 1[T<t(k)] 1[y in B_{t'(k)}], symmetrised and halved. The whole family (B_t)_t is given by three times for each y (closing time of xy, entry and exit of the cell), so there are e^{O(n ln n)} tests; V_F <= n. (C2) divided by n gives C n/j. True; the bound is uniform in x, Y, I.

### A6. (equi), (Srep), three balances
(equi): strip bound for x and for y. Balances: tests u(x)psi(y)1[c_x in I]1[c_y in I']1[T<s] times 1, times (1-S_T), and u(x)1[..]|N_T(k) cap O_T(x) cap Y|/(2 Lambda q). V <= 4n + (number of turns)*6/ln^2 n. For F: f_T = q(1-S_T(e_T)) and beta_n n/q = q make the two sides of (C1),(C2) equal. For A: (C2) and then the neighbourhood lemma for every x. B is A with the roles of the two sums exchanged. The error does not depend on delta_n, r_n, xi_n. True, two-sided.

### A7. Flags
For every shape p, cell, z: choose u = 1[Delta_x<0]: sum_x [Delta_x]^- <= eps_n n. Average over z, Markov, union over 3 r^r (T_1 r+2)^2+1 functions: number of flagged vertices <= n eps_n M(r_n)/xi_n. Step (5) makes delta_n n q rho q/8 claims in a window. So it is enough that eps_n M(r_n)/xi_n << delta_n, true for r_n slow enough, because eps_n was fixed before.

### A8. Last two windows
x is not flagged at s^0 since it still has an open pair at t^* >= s_w. (a) row test 1[s^0<=T<t]1[k in O_{s^0}(y)]. (b) row tests psi 1_I and psi 1_I (1-S^fr): V <= Lambda + (n/l) Theta/q = O(n^0.4 ln^5 n), number of tests e^{O(r_n ln n)}. The two sides differ by q sum over plays xk of psi(k)(S^fr_T - S_T)(x,k) >= -q(Lambda q 2 theta_n + 3 sigma_n q (Lambda+1)), by the fast partner lemma. (c) drop the plays at k after s^0, test (1/q)|N_{s^0}(k) cap O^u_T(x)|_psi, then the neighbourhood lemma for this x with t=s^0, t'=T. Errors C/j + C theta_n + C sigma_n + C eps_n; r_n theta_n = 1/r_n. Extra condition on r_n: r_n/j -> 0, r_n eps_n -> 0. True.

### A9. Compactness, simple facts, limit properties
Standard. (iii) needs v bounded, (ii) needs f_n uniformly bounded (it is said: all functions bounded). limprop (c): in 2h nq turns the clocks grow in total by C h n, so the average length of {c: |tau_y(c)-s|<h} is <= Ch.

### A10. Equation of the bulk
From the balances with u, psi; S_T -> S_n(x,y;c^x,c^y) by (Srep), S_n -> S in L^1(C(K)). For (A): the integrand is a triangle D(x,k) D(k,y) H(x,y); cut norm convergence is enough; the cut-offs 1[c^k(ky) <= c^k(xk)] and 1[c^x(xy) > c^x(xk)] are discontinuous only on strips of small measure (strip bound for k, for x). Equality holds in the limit. (B) is (A) with x,y exchanged.

### A11. S of the marked row
|N_t(y) cap O_t(x*)|: neighbourhood lemma for x*. |N_t(x*) cap O_t(y)|: for t <= s^0 not flagged; later O_t(y) in O_{s^0}(y), Lemma last (a), and O_{s^0}(y)\O_{t^*}(y) is small for average y.

### A12. Equation of the marked row
Weights: products of numbers u_{i,chi}(y) and 1-u_{i,chi}(y) with positive coefficients (Bernstein) are averages of psi_{p,z} over z with weights chi; so the sum of negative parts over z is enough. Number of cells (T_1 r+2)^2 times xi_n = r^{-3} -> 0; in the window T_1 r+2 cells times eps'_n -> 0. Limits: one factor converges in the cut norm, two converge weakly: enough. Then all factors that depend on the pair (k,y) of the bulk are T-measurable, so D*, H* can be replaced by conditional expectations. For (B*) the closings at y in the window are o(1) for average y, so only the balance at s^0 is needed. Closed or half open intervals [0,c''] make no difference: for fixed k the atoms of D-bar_k in the clock of k are countable, and the strip bound for k says that for almost every y the measure D_{ky} does not charge them.

### A13. Path lemma
E: image of the measure on Gamma. A with U = open interval (c_i(la_1),c_i(la_2)), B in the same way (M is absolutely continuous, so end points do not count). Then M_ik([0,c_i(la)]) + M_ki([0,c_k(la)]) >= Q_ik(la) increments: for partner z that does not jump at the same time, product rule; for z that jumps at the time s, ordering in the clock of z gives 1[c1<=c2]+1[c2<=c1] >= 1, so the product of the two jumps is covered. When k jumps, c_i does not move and M_ik has no mass there, so H_i^c(y_k)=H_ik(la) for M_ik-almost all c.

### A14. Sampling
At most one l jumps at s(la), it costs C/m; for the others (rowpath) gives functions of (c_i,c_k) and y_l only; for fixed y_i,y_k the y_l are independent; monotone in c_i and c_k, net of mesh m^{-1/4}, Hoeffding, union over m^2 pairs.

### A15. Comparison
Plan: groups 0..m, D^ = theta D on a grid of la with mesh m^{-1/4}. Then beta (D^2)^ = beta' Q^, |Q^-Q| <= C m^{-1/4}. With h = H e^{beta' Q}, h^ = H^ e^{beta' Q^}: dh <= -theta^2 beta (1-S) e^{beta' Q} dD, dh^ = -theta beta (1-S^)^+ e^{beta' Q^} dD. As long as h <= h^: S^ >= theta S - C m^{-1/4}, so theta(1-S) - (1-S^) >= theta - 1 - C m^{-1/4} > 0, and the order is kept. H^ cannot reach 0 before the planned amount is played, because h >= 0 and h^ falls more slowly. (H_beta) gives theta S <= S^ + C m^{-1/4} <= 1 - eta + C m^{-1/4}. The error is not summed.

### A16. Corollary and conclusion
Corollary: law of y_1. Conclusion: let xy be open at t^* with S >= 1-eta/2. After the last time with S < 1-3eta/4 there were >= eta q/4 plays at x or y, so >= eta q/8 at one of them, v. At each of them step (4) claimed rho q/20 pairs vz with S >= S(x,y) >= 1-3eta/4. That is cn vertices z. Put x* = v. By A11 and the convergence S*_n -> S* a set of z of measure >= c has a point of Gamma*_z with S* >= 1-3eta/4 - o(1), against the corollary.

Result of the blind phase: no statement was refuted; all could be proved. The printed proofs are compared in part B.


## B. Comparison with the printed proofs

### B1. Calibration theorem: MY PROOF DIFFERS BUT STATEMENT TRUE
The printed proof is shorter and better. It compares inside one turn: sum over F of kappa lambda_F Delta_F <= f_t (v - m_t), where v is the largest G_t on the claims and m_t the smallest G_t on the open pairs before the turn; then q(m_{t+1}-m_t) telescopes. The same f_t stands on both sides, so the mismatch 3/(eta j) that I feared does not occur. Every constant was recomputed: |u| <= 8c <= 1/5; |e^u-1| <= 1.2|u|; e^u <= 1.3; u^2 <= 16c kappa a_F + 16c^2 rho_F; coefficients 18.4c - 23c < 0 and 18.4c - 0.7 < 0 for c <= 1/40; |m_t| q <= c Phi_t; Phi_t <= 2. (C1) follows with 23, (C2) with 24.
Numerical test: one class, 24 moving tests, four kinds of Maker, turns of other classes in between, random other claims: Phi_{t+1}-Phi_t <= q(m_{t+1}-m_t) was never violated.
Only remark: in the very last turn of the game (fewer than f_t open pairs) the inequality of that turn is not covered, see C1.

### B2. Degrees and sets: MY PROOF AGREES
Same tests. due <= 1.1 n, degree <= 2.2n/(eta q), below Lambda q = 5q/(eta beta'). In (b) the coefficient from the proof is about 2/(eta q); 5/(eta q) is safe.

### B3. Loads: MY PROOF AGREES
Same backward argument. The printed version controls alpha_i by |X_h| >= M_h/(2l), mine by a product; both are correct. Checked separately: X_i and the set served in the same turn overlap only in vertices with load 0 after the turn; the cost of one step back is at most 5q; the number of steps back is at most Cnq, so the logarithm is at most 2 ln n + 1; first failing turn is used correctly (the bound 3q for one load needs (a) only for earlier turns). (b), (c) agree. A greedy adversary in the pure box game stayed at load l.

### B4. Fast partners: MY PROOF AGREES
"Full play" is the same idea. The injection "bad play xk -> last play at x before it" is correct, and the second case gives >= theta_n q - 2 full plays at k, more than the possible number E. The window of the lemma covers [s^0,t^*) also for w=0 and w=1.

### B5. Neighbourhoods: MY PROOF AGREES
Same test, same parameter count, V_F <= 2n.

### B6. Three balances: MY PROOF AGREES; one wrong sentence in the printed proof (GAP of weight zero)
Place: last sentence of the proof of the lemma on the three balances: "With I=[0,infinity), and the names x,y and the sets X,Y exchanged, it is the claim for Delta^B."
What the choice I=[0,infinity) gives after the exchange is a balance over the closings by plays at y with the cell in the clock of x. The definition of Delta^B has the cell in the clock of y, for the closings and for the free pairs yk. It is this version that is used later: (B) and (B*) have U in the clock of y.
Repair: take I'=[0,infinity) in both cases. In fact sum_x u(x) Delta^B_x(psi;I') = sum_x psi(x) Delta^A_x(u;I') is an identity (rename x and y), so the claim for Delta^B is the claim for Delta^A with u and psi exchanged. The statement is true as printed. The set Y_{I'} in the test, and the cells in the neighbourhood lemma, are then not needed at all.

### B7. Flags: MY PROOF AGREES
Count of functions and of turns checked: 0.4 delta_n nq (1+o(1)) + 1 < delta_n nq - 1.

### B8. Last two windows: MY PROOF AGREES
Same four tests. V <= C + n Theta/(l q) = O(n^0.4 ln^5 n). The direction of every one-sided step was checked: S_t(x,k) <= S^fr_t(x,k) + |N_t(k)\N_{s^0}(k)|/q makes the free claims at x at least as many as needed; in (c) N_{s^0}(k) is smaller than N_t(k) on the left side and O_T(x) smaller than O^u_T(x) on the right side.

### B9. Compactness, simple facts, limit properties: MY PROOF AGREES
(The averages over a regularity partition cost a factor 2 against the Frieze-Kannan step function; constants only.)

### B10. Equation of the bulk: MY PROOF AGREES
Both proofs give equality; the text states only the inequality that it uses.

### B11. S of the marked row: MY PROOF AGREES

### B12. Equation of the marked row: MY PROOF AGREES
Points that I expected to fail, and why they do not:
- Correlation of H*^c(y) with the rest. In (A*) H*^c(y) is multiplied by D^{c''}(k,y), which is T-measurable in y; D*_k is integrated against D^{c''}(k,y), T-measurable in k. The two starred quantities have different variables y and k, and they are coupled only through a bulk kernel. So one conditional expectation for each is allowed.
- (B*): D-bar_k([0,T_1]x[0,c'']) can jump in c'' (the marked row may be played out in no time, seen from the clocks of the others). The claim with the closed interval would be false if D_{yk} charged the same line. The strip bound in the clock of k excludes this for almost every y. The printed proof says this, and it uses lower sums with a_{l-1}, which is the correct direction.
- The closings at y in the window [s^0,t^*) are dropped on the left and are o(1) on the right.
- Nonnegative Bernstein coefficients are needed since only one-sided bounds are known; the factors chi-bar - u are available because 1-alpha is in the list.
- Summation over cells: (r_n)^2 xi_n = 1/r_n and r_n eps'_n -> 0.

### B13. Path lemma: MY PROOF AGREES
The printed proof shows the exact formula Q = M_ik + M_ki. Checked for: z jumps between, i or k jumps, k=0, i=0. It uses that D_iz and D_kz have no common atom in the clock of z; correct for almost every y_k, also when one row is the marked one.

### B14. Sampling: MY PROOF AGREES
O(m^2.5) events, each of probability <= 2 exp(-sqrt m).

### B15. Comparison: MY PROOF AGREES
theta^2 beta (1-S) - theta beta (1 - theta S) = theta beta (theta-1) for every S. The order of constants is correct: C_1 = C_3 does not depend on C_2. The argument that H^m stays positive (U^m >= kappa D and U^m >= 1 - C_4 D) is correct. During one play ik the term (D^2)_ik does not change because no pair ii is played.
Numerical test with 12 groups, beta=2.1, theta=1.1, four plans (stars one after the other, random, bipartite, greedy for S): the comparison plan had H^ >= H and S^ >= theta S at every step up to rounding, and no play was blocked.

### B16. Corollary and conclusion: MY PROOF AGREES
Marked vertex: it is chosen for each n before the limit, from the pair that breaks the bound. The step (4) gives >= eta rho q^2/160 different partners y with S >= 1 - 3 eta/4 - 1/q. This is a positive share, so "almost every y" in the corollary is enough. The times t(y) may lie before s^0; the lemma on S of the marked row covers them, because the first flag quantity contains the maximum over all t <= s^0.
Special case tested by hand: t^* = o(nq), only a star at x*. Then the common path moves only the row 0, and the comparison plan is a star at the group of mass m^-2. This is correct.

## C. Points that a proof needs and the text does not say (all harmless)
C1. Last turn. If at most f_t open pairs are left, Breaker makes fewer than f_t free claims. Then the estimate sum kappa lambda Delta <= f_t (v-m_t), and "each turn has more than eta q/2 free claims", are not true for this turn. Repair: Z_F changes by at most 2q in it, and Phi <= 1/(1-c) instead of 2 leaves room (q/c)(ln 2 - 0.03) > 2q. It is also irrelevant for the theorem: in the proof by contradiction t^* has an open pair, so no such turn comes before t^*.
C2. The sentence on Delta^B (B6).
C3. The constant 1 is in the list of kernels only if it is put there (or if the function 0 is one of the varphi_i). Add it.
C4. chi_h is a step function on [0,1] whose steps need not end at multiples of 1/n; on the finite board use its averages over the vertex intervals. Error O(1/n).
C5. Order of choice: eps_n (from the calibration, uniform in the cells with r <= ln n) first; then r_n with eps_n r_n^{r_n+C} / xi_n << delta_n, r_n eps_n -> 0, r_n/ln ln n -> 0; then xi_n, delta_n, theta_n, sigma_n. The text says this, in two places.
C6. "Large n" means at least ln ln n >= 40 already in the calibration theorem. The result is purely asymptotic (the text says that no bound for n is given).

## D. Dependency graph
calibration -> sets -> loads (uses sets (b) at the state after Maker's play) -> fast partners;
calibration, sets -> neighbourhoods -> (Srep);
calibration, loads (b), neighbourhoods -> three balances -> flags (with neighbourhoods);
calibration, loads (c), fast partners, neighbourhoods -> last two windows;
compactness, simple facts, strip bound -> limit properties; with three balances and (Srep) -> equation of the bulk;
(Srep), loads (c), flags, last (a) -> S of the marked row; with flags, last (b),(c), limit properties -> equation of the marked row;
limit properties, both equations -> path lemma; limit properties -> sampling; path, sampling, hypothesis (H_beta) -> comparison -> corollary;
corollary, S of the marked row, step (4) -> conclusion.
No circle. Two places look circular and are not: the bound for step (6) uses load bounds of earlier turns only (first failing turn); eps_n does not depend on delta_n, r_n, xi_n although the strategy does, because the calibration error of a test depends only on the test, its weight and its variation.
Strength: every use was compared with the proved form. Uniformity that is really used: neighbourhood lemma for every single x (used for x*) with two different times; balances for every psi, all s and cells; last two windows for every x with an open pair at t^*; S of the marked row only in average over y; both equations and the corollary only for almost every y; comparison uniform in la with a constant free of m; (H_beta) with eta free of the number and the masses of the groups, only for a != b. All are proved in this strength.

## E. Result

| Statement | Verdict |
|---|---|
| Calibration theorem | MY PROOF DIFFERS BUT STATEMENT TRUE (C1 for the last turn) |
| Degrees and sets | MY PROOF AGREES |
| Loads | MY PROOF AGREES |
| Fast partners | MY PROOF AGREES |
| Neighbourhoods | MY PROOF AGREES |
| Three balances | MY PROOF AGREES; one wrong sentence in the printed proof for Delta^B, statement true |
| Flags | MY PROOF AGREES |
| Last two windows | MY PROOF AGREES |
| Compactness, simple facts (i)-(iv) | MY PROOF AGREES |
| Limit properties | MY PROOF AGREES |
| Equation of the bulk | MY PROOF AGREES |
| S of the marked row | MY PROOF AGREES |
| Equation of the marked row | MY PROOF AGREES |
| Path lemma | MY PROOF AGREES |
| Sampling | MY PROOF AGREES |
| Comparison proposition | MY PROOF AGREES |
| Corollary | MY PROOF AGREES |
| Conclusion, transfer theorem | MY PROOF AGREES |

The working assumption "at least one statement is false" was not confirmed. No false statement and no gap of weight was found.

Not checked: Part I (the hypothesis (H_beta) for beta > 2, and its computer certificate); the cited theorems themselves (weak regularity, martingale convergence, Hoeffding, Bernstein); the lower bound; the real game on a finite board by simulation (the asymptotic range is out of reach). The numerical tests cover only the calibration inequality, a box game with one simple adversary, and the comparison plan with 12 groups and four plans.
