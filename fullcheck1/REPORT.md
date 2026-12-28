# Independent referee check of "The sharp threshold bias of the Maker-Breaker triangle game"

Text checked: paper/sqrt2.tex. Computer step: s1cert_all.txt, s1all.cpp. No other text of the repository was read.
Labels: CORRECT / WRONG / GAP (repairable, with repair) / UNCLEAR.

Status: complete.

## 1. Introduction

**Claim.** q*(n) = (sqrt2+o(1)) sqrt n; lower bound cited, upper bound proved.
**Proof of Theorem 1 from the two parts.** Given eps, take beta > 2 with sqrt(beta) <= sqrt2 + eps/2. Part I gives S_ab <= 1 - eta(zeta) for ALL pairs (a=b included), all masses, all plans; (H_beta) asks this only for a != b. Part II gives a win for q >= (sqrt(beta)+eps/2) sqrt n, large n. CORRECT.
**Heuristic for sqrt2 (star).** Threats of a new edge at a: up to xq; rest (1-x)q; sum q^2/2 against n. CORRECT as a heuristic.
**Same model in both parts?** Compared line by line: same S, same D^2, same forced factor exp(-beta d(D^2)), same free rate beta(1-S)^+, same start, same rule "until H_ab = 0". I also derived the scaling from the board (D = density * n/q, H = share of open pairs): m_a m_b n q dD plays, each closes q(1-S) pairs, out of m_a m_b n^2, so rate beta(1-S), beta = q^2/n; common neighbours of a pair: beta (D^2)_kl. CORRECT.

## 2. Part I, normalisation and one row

* Normalisation (m' = lambda m, D' = D/lambda, lambda = 2/beta; group O of mass zeta^2 = 1-2/beta): <D,H> unchanged, free rate beta*lambda = 2, beta D^2 = 2 (D'^2)'. CORRECT.
* (row1): <r+c> = int 2(rho+C) dt = int 2(1-A) dt = int 2(1-t+d) dt, so <f>+<eps>+2 int d = (1-x)^2. Checked by hand and on random plans. CORRECT.
* (row2): d(H e^u) <= -e^u dr <= -dr, so H <= (1-r)e^{-u}; c <= int e^{-u}du. CORRECT.
* x_a <= 1-zeta: from f_O = 1. CORRECT.
* a = b allowed: every formula stays true (dt = m_a dD_aa). CORRECT.

## 3. Part I, consequences of (H)

* Lemma rho: e_ak >= min(t,1-t) in both cases. CORRECT.
* Lemma dense: D_kj - L <= int(1 - rho/rho1)^+ dD because int 2 rho dD_kj <= 1; layer-cake formula; nu <= rho1/lambda0. CORRECT.
* Lemma pay: d_t = int_0^t (1-H_{k(t)k(s)}) ds, H <= exp(-2 D^2) <= exp(-theta), theta <= 2L = 1/rho1, concavity gives kappa; symmetrisation gives kappa/4 <(u^T)^2>. CORRECT.
* Lemma coupling. CORRECT.
* Circle? (H) is used only for times <= T0, and the conclusion is the strict inequality at T0. No circle.

## 4. Part I, near the axes

* 1-S = delta + P - s_b. Bound for s_b, bound for P, the split n = n^N + n^F, Jensen (W(1-e^{-X/W}) increases in W and in X), v >= w + w^2/2, B = delta^2+eps^2, both Cauchy-Schwarz steps: all rederived, constants agree. CORRECT.
* Scaling with e: every term agrees; the expression decreases in e. CORRECT.
* Box check: own program with other grids (300 and 1000) and another list of K: minimum .3899 / .3926 (> .36). CORRECT.
* Lemma both. CORRECT.

## 5. Part I, dual bound

* Lemma dual: sum m_j M_j - S_ab + ... is a sum of five kinds of nonnegative terms. Rederived. CORRECT. (The bracket for class i uses the class of g_j for plays aj, and the class of the partner for hits; both are the class of the play, so the sums fit.)
* Corners: each quadrilateral {0<=A<=t, lo(t)<=rho<=1-A} has vertices that are linear in t on every linear piece; hull = E. CORRECT.
* Lemma ext: (a) other closings to the end; (b) corners with rho = 0 are dropped with (rec), T_i convex; (c) for fixed f, M is affine in (dR,eps), extreme points; then convex in B, so f = e^{-U} or f on a border; q = 0 gives f = 0; (d) all hits before the closing, because phi(y)/y does not decrease; (e) the same for row b, then again row a if q became 0. Rederived. CORRECT.
  Numerical control: own hill climbing over general histories (8 events per row, several closings, hits in any order), 3*10^8 evaluations over the 99 squares: max(M - y0) = -.00027. No violation.

## 6. Part I, certificate

* Tree: own walk. Squares: 99 with certificate; the areas of all rules add up to 1; the file is read exactly to its end; the knots are those of the text.
* Items 1, 2, 3: own program written from the text (long double, slack 10^-9 instead of 3*10^-7, U,V <= 36 with own tail): all 99 squares confirmed, 4.8*10^7 rectangles. Smallest margin at rectangle centres 1.1*10^-5, square [.99609,1]x[.00781,.01172]; next 2.7*10^-4. This agrees with the numbers in the text.
* s1all.cpp was read completely and run: 99 boxes, 46842789 cells, VERIFIED. The code checks what the text says. One case is not checked explicitly in the code: case (1) with g = 0, class m-1; it is dominated by the cases g = e^{-V} and g = phi_{m-2} (T_{m-1}(z) = z increases). CORRECT.
* Tail bound: the change of F is at most e^{-32}(2 max alpha + (|K|+1+(32+ln(1/phi_{m-2})) gamma)/rho); smallest border is .09, so 52 is enough. CORRECT.

## 7. Part I, proof of the theorem

First failure time T0, finitely many pairs, continuity: (H) holds up to and at T0, some pair has equality, contradiction with the strict inequality; e_ab >= zeta > 0 always. CORRECT.
Simulation (own, 2*10^5 plans, random and greedy): min (1-S)/eta(e) = 1.95 at beta = 2.001.

**Part I: CORRECT.**

## 8. Part II, statement, constants, logical frame

**Order of choices.** beta, eps -> eta (Part I) -> theta, rho -> C_0, T_0, Lambda, T_1 -> j_n, ell, Theta -> eps_n (explicit error of the bulk lemmas; it depends on j_n and ln n, not on r_n) -> r_n, xi_n, delta_n, theta_n, sigma_n -> n -> the finite family of tests (all parameter values) with its weights -> Breaker's rule. Only after that Maker plays; only after that x*, y*, s^0, Y* are picked, and the sample y_1..y_m is drawn only in the limit objects. No choice uses a later one. "After the fact" parameters are harmless, because the family contains all their values.
**Is the strategy a function of the history?** Free claims: G_t is computed from Z, A, V, F_t before turn t, and the class from e_t. Steps (3)-(6): counters, present S, flags (all quantities in R_x(s) are known at time s, also min(tau_y(b), s/(nq))), loads. Yes. CORRECT.
**t*.** Whether t < t* is known before turn t. All statements are about turns before t*, Breaker's rule after t* is irrelevant, and the end shows t* = end of the game. No circle.
**Budget.** qS_t + f_t = q; (3)+(4)+(5) <= .425 rho q + 7; (6) <= .125 rho q. Total < (1+rho) q <= given bias. CORRECT.
**Number of threats** = q S_t(e_t) exactly, all threats are new because older ones were closed. CORRECT.
**(H_beta) against Theorem of Part I.** (H_beta) is needed for all pairs a != b, open or not, for finitely many consecutive plays, one group of mass m^{-2}, a constant eta. The theorem of Part I gives all of this. CORRECT.

## 9. Calibration

I redid the potential argument: sum kappa lambda Delta <= q(v-m_t); m_{t+1} >= v - delta; |u| <= 8c <= 1/5; coefficients (16c+2.4c-23c) < 0 and (18.4c - .7)c < 0 for c <= 1/40; so Phi_t <= 1 + q m_t <= 1 + c Phi_t. This gives (one), then (C1) with j classes, and (C2) with g_t f_t = n/q and |g_t - gbar| <= C_0/j. A turn without free claims in the class, and the case that no suitable pair is open, are covered (e_t was open, so G_t(e_t) >= m_t). Own random run (60 games, moving tests): Phi_t - (1+q m_t) <= 2*10^{-16}. CORRECT.
Error types (B) and (R): recomputed, n^{3/2} polylog, j n^2/ln^2 n, j n^{.92}: all fit. CORRECT.

**GAP 1 (formal, one line).** A test must have values in [-1,1] for every history. The threat test in Lemma bulk and F^3, F^4 in Lemma last have this only if |N_t(k)| <= Lambda q. That bound is Lemma sets(a), which is itself proved with the theorem on calibration for the same family. In the same way the bounds for V_F use Lemma load, which uses Lemma sets(b). Repair: cut the tests off at +-1 (or set them to 0 from the first violation on) and say that Lemmas sets and load are proved by induction on the turn: (C1) after turn t uses only turns <= t. Then nothing else changes.

## 10. Strategy, clocks, first consequences

* Strip bound: closings of all turns but the last are counted by the third term of the clock. CORRECT.
* Lemma sets (a): turns <= nq/(eta beta_n) <= T_0 nq; due <= 1.1 n; degree <= 2.2 n/(eta q) <= Lambda q; (b): the test counts e(X,Y)/2, free claims give at most |X||Y|/2; weights sum to < 1; constant 5/(eta q). CORRECT.
* Lemma load: service cost |K| <= 2|P|/ln^3 n; total <= rho q/8. The bound 2 ell by going back in time: I redid the induction for M_i, alpha_i, |X_i| (a vertex with a large load that was not served proves that the turn served loads of sum >= Gamma/2, each at least as large); harmonic sum 640 ell (1+2 ln n)/(rho ln^3 n) <= ell/2; end at a_{-1} = 0. CORRECT. (b), (c): CORRECT.
* Lemma fast: number of w-fast partners <= 5 delta n/sigma; full plays E = O(delta^{2/3}) q; injective map "play xk -> last play of x before it"; in the other case k has about theta_n q full plays, impossible. CORRECT.

## 11. Bulk statements

* Lemma rep: test with parameters x, Y, sigma_k, t_k, t'_k and three times for each y; n^{O(n)} values, V <= 2n; (C2) gives the sum of absolute values. The maximum over t, t' is inside the sum over k. CORRECT.
* (Srep): x and y exchanged, holds for EVERY y (also for x*). This is what is used later. CORRECT.
* Lemma bulk, free claims: F and F(1-S_t); f_t = q(1-S_t(e_t)); (C1) and (C2) together. Movement of S_t only on pairs that stay open, 6/ln^2 n per turn. CORRECT. Threats: number of closings = sum 2 Lambda q F_t(e_t), then (C2), then Lemma rep for each x. CORRECT. The bound is for all X, Y, so u = 1[Delta_x < 0] chosen afterwards is allowed.
* Lemma flag: Markov; number of quantities 1+3 r^r (T_1 r+2)^2; eps_n does not depend on r_n, so r_n can be slow; the pairs of flagged vertices are gone after .4 delta_n nq+O(1) turns. CORRECT.

## 12. The last two windows

* x* has an open pair at t* > s_w, so it was not flagged at s_{w-1}; for w <= 1 use s_0. The window s^0..t* is covered by the fast-pair counter of s^0. CORRECT.
* Row tests: parameters fixed at s^0, ln(1/w) = O(r_n ln n + r_n ln r_n); movement: Lambda from plays of x, n Theta/(ell q) = n^{.4} ln^5 n from services. CORRECT.
* (a),(b),(c): directions. (b) needs S_t(x,k) <= S^fr_t(x,k) + (new degree of k)/q: right, O shrinks and O^u contains O; Lemma fast bounds the last term. (c) N_{s^0}(k) instead of N_t(k) makes the left side smaller: right. CORRECT.
* r_n eps'_n -> 0 with theta_n = r_n^{-2}, sigma_n = r_n^{-8/3}: CORRECT, and compatible with the condition in Lemma flag (both only ask for r_n slow).

## 13. Limit

* Compactness lemma, facts (i)-(iv): rederived. The place where two only weakly convergent factors meet (B*) has a cut-norm convergent kernel between them; this is allowed. CORRECT.
* Limit measures, tau_x uniformly convergent and 1-Lipschitz, P lives on Gamma, a fixed s is a jump of almost no y. CORRECT, also if t* = o(nq) (then sigma* = 0, bulk trivial, the marked row jumps at 0; the special treatment of the line "clock 0" in (B*) is needed there and is present).
* Lemma eqbulk (E), (A), (B): CORRECT (in fact equalities).

## 14. The marked row

* x* has measure 0. Nothing is concluded for it from the bulk limit: its equations come from "not flagged at s^0" (before s^0) and Lemma last (after s^0). Only weak limits exist, and only averages over partners of the same kind are used (sigma-algebra T). S*, M*, N* contain the starred measures integrated against T-measurable functions, so replacing them by conditional expectations is exact. T x B and B x T measurable implies T x T measurable: right (commuting expectations). CORRECT.
* Lemma Sup: all t <= t*, error with small mean over y. CORRECT.
* Test functions: products of u_h and chibar_h - u_h, Bernstein; signs are right (all coefficients and all chi are >= 0). Sum over about r_n (r_n^2) cells costs r_n eps'_n, r_n^2 xi_n = 1/r_n. CORRECT.
* (B*): discretisation in both clocks, inequalities in the right direction, exceptional lines countable. CORRECT.

## 15. Comparison with finite plans

* Common path: at most one index jumps at a time; every point of Gamma_ik is met. CORRECT.
* Lemma path and identity (QM): product rule without common jumps; M has no atoms. CORRECT, also with index 0.
* Lemma lln: uniform in all clocks, so it does not matter that the path depends on all sample points. CORRECT.
* Proposition comp: induction rederived. Q^m is controlled for all steps by sampling, not by adding errors; S^m >= theta S - C_2 e; (H_beta) gives theta S <= 1 - eta + C_2 e; gain beta'(1-S) - beta theta(1-theta S) = beta theta(theta-1) for every S; U^m >= max(kappa D, 1 - C_4 D) >= kappa/(kappa+C_4) keeps all plays legal, also at atoms of D_ik; C_1 = C_3 does not grow. Direction: the finite plan has MORE open pairs than the board, so S^m bounds theta S from above. No circle. CORRECT.
* Corollary: the statement for y_1 does not depend on m. CORRECT.

## 16. Conclusion

* One of x', y' is played >= eta q/8 times while S(x*,y*) >= 1 - 3 eta/4; each time step (4) claims >= rho q/20 other pairs with S >= 1 - 3 eta/4; so Theta(n) different y. The choice of y* depending on n is harmless, y* is not used in the limit, only the set Y* of positive measure. CORRECT.
* (c,c') is close to Gamma*_y for most y (almost everywhere, then in measure), Lipschitz, (1-eta)/theta < 1 - 3 eta/4. Contradiction. CORRECT.
* From "S < 1 - eta/2 always, n large" to "no triangle": in every turn threats + free claims = q <= bias, f_t >= 1; if fewer pairs are open, Breaker takes all; Maker cannot take a threat because none is open at his turn. The last turns are covered. CORRECT.

## 17. Attempts to beat this strategy with q = 1.5 sqrt n (beta = 2.25, zeta = 1/3)

1. Star at a. Stopped by (C1) for the test 1[a in e]; the degree ends at (1-zeta) q = 2q/3.
2. Prepare many half stars, choose the pair late, among exceptional vertices. Bulk lemmas allow o(n) bad vertices, but to raise S(x*,y*) from 1-3eta/4 to 1-eta/2 Maker needs about eta q/8 more plays at x*, and step (4) then takes x*y* or shows Theta(n) equally bad y. Stopped by Section 16 with Corollary Sstar.
3. Play one row in o(n q) turns, so that no checkpoint reacts. Stopped by Lemma last (row tests).
4. Play each partner k just before x*k. Stopped by step (3) and Lemma fast.
5. Make many irregular rows. At most delta_n n of them for each checkpoint, killed by step (5).
6. Hide late closings so that test values move too fast. Stopped by the loads, step (6).
7. A few rows built at the same time against each other. Pairs inside the set are fast pairs; for the other n - o(n) partners y the row y is static, and case 3 applies.
I found no plan that gets through.

## 18. Wording and small slips

* GAP 1 above (cut-off of the tests, induction on the turn).
* "The constant 1 is in the list": it is not automatically in the list (kern); it has to be added.
* Step (4): "present value S" should be defined (N after Maker's move, O after steps (1)-(3)); the conclusion uses exactly this.
* Introduction, Part I: "limits how densely Maker can have played between two groups": Lemma dense limits only the average excess over a row, not a single density.
* Introduction, Part II: "every pair is then closed at least as fast as in the group model": proved for almost every pair, and for the marked row only on average over partners of one kind.
* "For large n" includes j = lnln n >= 40, that is n >= exp(exp(40)). This should be said once; the theorem is purely asymptotic.
* The text says that the first program does not round rigorously. Better: call the outward-rounding program the official check. My own third program agrees.
* "The functions tau_x converge for almost every x" needs one more subsequence.

## 19. Verdict

The theorem is proved by this text, after the formal repair of GAP 1. No mathematical error found. The computer step was confirmed independently.

Not checked: the cited results (lower bound, weak regularity, martingales, Hoeffding, Bernstein); the second program named in the text (not read, not run); the paragraphs "Tests, not part of the proof"; rounding of my own program is long double with slack 10^-9, not interval arithmetic; the PDF was not compared with the source.
