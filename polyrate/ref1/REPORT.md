# Referee report on `sqrt2_poly.tex` (polynomial error term, Part II)

Line numbers `l.` are those of `sqrt2_poly.tex`. All of Part II was read line by line and every estimate redone by hand.
Taken as given: Theorem 2 (A:main) with its explicit delta, for any finite Omega; the lower bound; the literature.
Notation: N = n^{1/100}, L = Lambda, V = movement of a test, `C`, `C_R`, `C_*` as in the text. A bulk test has relative error
err/n^2 <= C_* (N^2 q ln n / n + 1/N + 1/N), a row test err/n <= C_* (1/N + n^{-0.02}).
`changes.diff` agrees with a fresh diff of the two sources. Part I and the appendix are unchanged except for one introductory sentence (l.79).

## 1. Table

| Lines | Claim | My own bound | Verdict |
|---|---|---|---|
| 183 | "large" means ln n >= (2/k)^{K_0} | contradicts l.24, 222, 631 (n >= (2/k)^{K_0}). I looked for a place that needs the stronger condition: there is none | WRONG SENTENCE, left over (S1) |
| 184-194 | sigma, zeta, eta | sigma = zeta^2 = k/(4+k), eta = zeta/8; h(1-zeta/2) >= zeta/8; S <= 1/2 for levels <= 1/4 | CORRECT |
| 213-224 | hierarchy, no circle | mu <- kappa; R <- mu; eps <- mu,R; nu=xi <- all these; K_0 <- the counts, which contain only K_1..K_4. C_* <= n^{1/1000} and C_* n^{-1/200} <= n^{-1/300} <= nu^2 need only n >= (2/k)^{K_0} | CORRECT, tested with explicit constants (section 3) |
| 235-256 | calibration | coefficients 18.4c-23c < 0, 18.4c-0.7 < 0 for c <= 1/40; types cost C_0/j_0 A; all with j_0 = N | CORRECT |
| 261-265 | bulk and row tests | n^{1.52} ln n, n^2/N, N q * nq/N^2 = beta_n n^2/N; row: n^{0.52} ln n, 72 n/N, n^{0.98} | CORRECT |
| 268-286 | strategy, clock, strip bound | 0.425 rho q + 7 < rho q/2; at most 3q closings per turn | CORRECT |
| 290-311 | sets, loads | as in the earlier version; no mu, R, eps occurs | CORRECT |
| 313-316 | fast partners | E <= 100 nu^{2/3} q/(rho beta); needs nu^{1/3} <= rho beta/400, theta q >= 12 | CORRECT |
| 319-325 | representation lemma | parameters n^{Cn}, V <= 2n; error 2 C_0 err/n, the same bound for every fixed x | CORRECT |
| 327, 337-348 | balances for P in Q | parameters 2^n, abs Q, n^C; for a fixed P the test is known before the turn; V <= 3n + 4 C_0 nq/N^2; hits: error L beta_n o(n^2) and n beta_n C_0 o(n) | CORRECT |
| 350-373 | weights, cut at A | see 2.3 | CORRECT |
| 378-394 | w_{s'} in K_s for s <= s' <= t* | (K2) C_0/R + 3 C_0 q/n; (K3): the inequalities (B:comp) at s' survive the minimum with s/(nq), even without 1/R. So the row of x* at t* lies in K_{s0}(x*) | CORRECT |
| 387-392 | K_s convex and closed | (K1)-(K3) are finitely many linear (in)equalities for fixed tau | CORRECT |
| 396-411 | derived quantities, self-tests | U <= C_0^2, eta <= rho <= 1; R_1+R_1^3+R_1^2+R_1 <= 4R_1^3 tests; abs H_u <= 1+3nR_1 | CORRECT |
| 414-423 | smoothing lemma, both lists | see 2.2 | CORRECT |
| 426-428 | ln abs J_s(x) <= C_* ln n | ln abs V + ln(R_1(n+2)) | CORRECT |
| 430-435 | ln abs Q <= C_* n ln n, fixed before the game | tau: 2 n R_1 ln n; U: C_* n; last kind n ln(1+abs J) = C_* n ln n | CORRECT |
| 437-445 | omega_y, averages (a), (b) | average of omega <= 12 beta_n nu + 12 q/n^2; (a) 4R_1^2 eps; (b) 8R_1^2 eps | CORRECT |
| 453-463 | flags, killing time | the union of the bad J over x is a relation in Q (or X with times t_x); #flagged <= C_* n/(N xi); time o(nq) < nu nq - 1 | CORRECT |
| 465-481 | frozen tests | tests numbered by (s0, x, i, y or number of J): C_* ln n; V <= C + n^{0.46}; the factor A is divided out in F^5 | CORRECT |
| 483-487 | (a), (b) | error 2 theta(1+L) beta_n + o(1); the fast lemma covers s_{w-1}..s_{w+1} >= t* | CORRECT |
| 489 | (c) | 2 L beta_n/N^2 + C_*/N; then the representation lemma with the times s0 and T | CORRECT |
| 491-493 | (d), for all t <= t* | second order C A q; W <= W^fr + beta_n A C_0^2 omega_y; for t <= s0 it is (F3) | CORRECT |
| 497-509 | threats in terms of rows | 4 C_0(1/R + 3q/n); for x*: xi + C_0 omega_y + 2/N^2 + C_*/N | CORRECT |
| 535-540 | (T1), (T2) | increments <= 1/R + 1/(nq) | CORRECT |
| 542-547 | errors <= mu^6/R_1^2 suffice | bad vertices: mu^3 n/R_1 + 4 mu^5 n/R_1 <= mu n/2; mass of B_a <= mu/2 + mu^2 | CORRECT |
| 557-569 | (T3) for vertices | see 2.4 | CORRECT |
| 571-577 | (T3) for * | see 2.4 | CORRECT |
| 579-585 | (T4) for both | see 2.5 | CORRECT |
| 587-628 | from the table to rows | see 2.6 | CORRECT |
| 631-640 | many bad pairs, contradiction | delta rho q^2/320 >= delta rho n/160 > 2 mu n; mu + 2/q < delta/8; the errors are added over all (i,i'), so cells that depend on y do no harm | CORRECT |
| 642-644 | final computation | (1+k)(1+k/4) <= 1+3k/2; k sqrt(2n) >= 4; 4 n^{-1/K_0} sqrt(2n) + 1 <= 5 n^{-1/K_0} sqrt(2n) | CORRECT |

## 2. The eight points of the task

**2.1 Constants.** No hidden exponential. The former constant exp(C/kappa) is replaced by A = 4/mu, and A occurs only in C_* errors and in
C A omega_y (average C A nu, an `error`). The C/R errors never meet the factor A: in l.584 one divides by phi(q) first. The C/R errors are
pointwise (strip bound), or an average over y for EVERY x (l.583); they enter with the factor sum_{i,j} D^{ij} <= C_0, not once per cell.
All errors that are small only on average are summed over the at most R_1^2 pairs of cells, but with C_R in front, and eps, xi, nu
are chosen after R.

**2.2 Smoothing and its lists.** Projection to a convex set that contains w does not increase the distance to w, so each step gains eps^2, and there are
at most m/eps^2 steps. The self-test used in step k is made from u_k and not from the final u; this is right, because the process stops only
when u_k passes its own tests. u_{k+1} is a function of (u_k, a, theta, tau), so counting sequences is legitimate:
ln abs U <= (2m/eps^2)(2n + C ln R + C), ln abs V <= (2m/eps^2) ln(2m(3nR_1+1+4R_1^3)). No circle: tau^s, u_s, V_s(x), J_s(x) are functions of the
position at time s; the tests are indexed by all possible values before the game (bulk), or by a number in the list J_{s0}(x) (row tests).
The tuple v of x* depends on the future after s0, but its sets are in the list that is known at s0, which is all that is used.

**2.3 Weights.** e^u <= 1+u+u^2 for u = beta_n Delta Q <= 1, also after the cut. Second order: at most C A per turn (sum of (Delta Q)^2 <= C q^2/n), in total
C A n^{3/2}. Movement: n (times t_x) + 4 C_0 nq/(L N^2) + C n (growth of Q), so V <= C_* nq/N^2. W_t(x,y)/A is nondecreasing in t with values in
[0,1], as the representation lemma demands; the second term of chi_t is covered by r_y = min(closing, t_y). The two rewritings
(threats = c+c', first-order growth) were also tested numerically.

**2.4 (T3).** The order of replacements is right: inner functions first, against TRUE outer functions that are bounded by C_0 resp. 1
(Lemma B:avg), then the outer function, against the SMOOTH inner ones. The tests needed in the last step are exactly 1_P rho^{i'j}, 1_P U^{i'}/C_0^2 and
1_P for the components D^{i'j}/C_0, H^{i'}, H^i: all in Psi. For *: D^{<=i'}(x*,.) and H^{i'}(x*,.) are tested against H_#^j(y,.), D_#^{<=j}(y,.), 1, and
D^{i'j}(x*,.) against D_#^{<=j-1}(.,y): all in H_u, for every y. Times: H_{t*} <= H_{s0} has the right sign; D_{t*} - D_{s0} costs C_0 omega_y;
for hits after s0 one needs only D~_{s0}(k,y) >= D_{s0}^{<=j-1}(k,y), which is trivial. H^{i'} = 1 implies y in O_T(x), since c_x(T) <= b_{i'}.

**2.5 (T4).** With varpi = 1/phi(q) one has varpi W = phi(Q)/phi(q) >= 1 - beta_n (q-Q)^+, also with the cut. The sets {varpi > u} are in Q resp. in J_{s0}(x*).
The partner's claims that are too late were made in at most 5nq/R + 1 turns, which gives 30 beta_n C_0^2/R on average over y, for every x.
j(x,y;i) uses clocks at s0, and tau^{s0} <= tau^{t*}, so this is right also for t_{x*} > s0. The self-test for hat P has the absolute value inside the sum
over x, which is needed to get a number r_x for each x.

**2.6 Rows with one block per (vertex, cell, cell).** The masses m_K enter only through averages and through the length m_K D^{ij}(a,K) of a block; this gives
density (beta'/2) D^{ij}. Nothing uses the number of elements, m_K = 1/n, or D^{ij}(x,y) = D^{ji}(y,x). K = a may occur (smooth rows need not vanish on the
diagonal) and is harmless; so is the vertex x* as a partner in the row of *, since it then has the row of u. l-1 <= j(K,L;j) holds with 4/R, the text has 5/R.
(R2) for a row uses (T4) only for good partners, and partners outside B_a are good.

**2.7 Flags and last windows.** x* has an open pair at t*, so it is unflagged at s0 = s_{w-1}; (F2), (F3) are then available for all J in J_{s0}(x*), and v is in V_{s0}(x*).
For w = 0 everything at s0 = 0 is trivial.

**2.8 Conclusion.** Correct, see the table.

## 3. Scripts

* `constants.py`, `constants.log`: my list of all requirements with explicit constants in place of C, C_R, C_*, o(1). The literal choice (B:choice)
  is consistent on 12 values of kappa from 1 to 1e-30 with K_1..K_4 = 27, 43, 461, 948 and K_0 about 200000. With absolute factors allowed, the
  smallest powers of kappa are 2 (mu), 3 (1/R), 34 (eps), 69 (nu, xi), 14450 (1/n). So the proof as written gives c of the order 1/15000
  (1/200000 if (B:choice) is taken literally). Do not quote this number without a separate check. Most of it comes from N = n^{1/100}.
* `rows_check.py`, `rows_check.log`: 36 simulated games on at most 140 vertices; exact tests of (K1)-(K3) with the clocks of an earlier time, (T2), the strip bound,
  (B:cellS), "H^i = 1 implies open at t_x", the inequalities for the hits in l.565, the late claims in l.583, and the rewritings in 2.3. No failure. This tests identities,
  not the asymptotic statements.

## 4. Findings

SERIOUS: none.

SMALL (none of them affects the truth of the theorem):

* S1, l.183. "ln n >= (2/kappa)^{K_0}" is left over from the version with the logarithm. Read literally, Part II would prove only the logarithmic rate.
  Repair: "n >= (2/kappa)^{K_0}". Routine: (B:small) and all later estimates use only this.
* S2, l.268/542 and l.418-423, 577, 640. theta is nu^{1/3} and also a test function, both inside the proof of Proposition B:sys. Repair: another letter for the test function.
* S3, l.579-583. "s = t* for x*" and j = j(x,y;i): in (B:quant) j is defined with tau^s. Say here that j always uses the clocks at s0.
* S4, l.389/392. The strip bound is stated for a < c <= b, but I_1 = [0,b_1] contains 0. Say: take a < 0 and let a tend to 0.
* S5, l.57. The sentence that the version has not been refereed has to be updated.

## 5. Verdict

**Proved**, given Part I and the lower bound; the only correction that the statement of Part II needs is S1 (one symbol, routine).

## 6. What I did not check

* Part I with its computer step, the appendix, the Lean proof, the quotations from the literature, the dates in the section on parallel work.
* The value of c beyond the power counting in section 3.
* The unchanged lemmas of Part II (l.235-316) were recomputed, but I also knew that an earlier report had accepted them.
* The simulations are weak tests; the verdict rests on the hand computation. This is one reading by one referee. No formal check of the new part exists.
