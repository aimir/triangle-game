# link2: from a continuous model with a margin to the real game (working notes)

Every statement is marked PROVED, NUMERICAL or HEURISTIC. Units: beta = q^2/n, level = Maker degree / q. "open" = unclaimed.

## Check by a second AI agent
* All proofs in `link2.tex` re-derived line by line, no gap found: Lemma 1, Lemma 3, Theorem 2 (hypotheses of transfer2 Lemma `whp`(b) compared), Proposition 4 (hit counts, phase (B), the gap 1+rho, the last pair), Theorem 5 (order of constants, (R1), (R2) from Corollary 1 of `realgame/typed_concentration.tex`, the inequality dS <= -dphi(I)). No person has checked them.
* `two_stars.cpp/.txt` (NUMERICAL, own code): climbing over splittings and orders of play in the continuous form of Theorem 5(c). The largest value tends to 1-zeta as the step goes to 0 (.9010 against .9005 at beta 2.02), so the bound looks sharp. Without memory the same search reaches 1.0 to 1.8.
* What is NOT covered must not be forgotten when this is quoted: the set W of centres is known and fixed, all plays are between W and J, leaves have small level, and exceptional pairs are not closed.

## 0. Target theorem and model (statement fixed; proof status: see the sections below)
**Model P'(K).** K types, masses m_i (sum 1), Maker density d_ij, survival F_ij in [0,1] (start 1), booked loss by forced claims E_ij >= 0 (start 0), open share W_ij = F_ij - E_ij. T_i(j) = sum_k m_k d_ik F_kj, S_ij = T_i(j)+T_j(i).
Differences to P, each of them harder for Breaker:
* (J) jumps: Maker plays (i,j) with S_ij <= 1-eta/2 by an amount dd with max(m_i,m_j) dd <= delta; Breaker answers afterwards. (In P dd is infinitesimal.)
* (M) Maker decides how many threats are real: forced amounts f_jk between 0 and the P-value, W_jk drops by f_jk, Breaker's free budget is beta (1 - forced part) instead of beta(1-S).
* (C) Breaker sees only labels: K^{o(1)} labels, K^{o(1)} label changes per type; a free claim is (x, set R of labels), it multiplies F_xy, y in R, by a common factor and costs that factor times sum_{y in R} m_x m_y W_xy.
* (X) S <= 1-eta is required for pairs with F_ij >= xi only (xi small constant); this one helps Breaker.
**Target (T).** If for every beta > beta0 there are eta, delta, xi such that Breaker wins P'(K) for all K and all masses, then q*(n) <= (sqrt(beta0)+o(1)) sqrt n.
The real game is the instance K = n, m = 1/n, dd = n/q of (J): then d_ij = n/q on Maker's edges, beta K_ij = number of common Maker neighbours, and P's factor rho_ij is the indicator "no common neighbour". The model has no n in it, but K is not bounded.

## 1. Ideas, not yet proofs (HEURISTIC until marked otherwise)
* **Hazard coupling.** Every pair e gets an independent uniform number z_e. Breaker keeps F_e and really claims e when F_e falls below z_e. For a FIXED matrix F the numbers |N(u) cap U_v| are binomial sums, both tails, no supermartingale needed.
* **Description length.** The union bound needs only: the matrix F(t) is described by M bits per vertex up to error eps, M = o(sqrt n). Then for each u all but k = O((M+ln n)/eps^2) vertices v have |N(u) cap U_v| <= sum_{w in N(u)} F_wv + eps q.
  Rounded potentials of the mixture lemma change only O(ln n/kappa) times per vertex (range of D and c is O(n), step kappa n/ln n), so need-based claims have M = polylog n. This would settle (R) with respect to the INDIVIDUAL survival numbers. It does not say that their sum is what P predicts.
* **Cleaning by a queue.** At most n k pairs are ever exceptional; with kappa q spare claims per turn each is claimed O(k sqrt n) turns after it became exceptional; in that time the prediction moves by o(q) if labels change slowly. Would replace the big-vertex step of transfer2.
* **Slow relabelling.** One relabelling every tau turns, always the vertex with the largest deviation: by the box game no deviation exceeds O(tau q ln n) claims, which is far below kappa n/ln n.

## 2. Failed or doubtful ideas
* Computing forced losses with the P-value for single vertices is wrong: if N(u_i) = O + C_i, O = pairs already lost by threats, C_i = pairs of v already closed by free claims, then no threat is real, but P books a loss of F on C_i. So v has more open pairs than the model says. Counting shows that at most O(sqrt n ln n/kappa^2)
  vertices v can suffer an error kappa n (HEURISTIC), too many to close at once. Hence (M) in the model.
* Extra claims at v that compensate for this go to the right label, but a later splitting of the label can put them on the wrong side. Not solved; this is why W is booked with the real number of threats.
* Letting Maker play pairs with F = 0 in the model is too strong: a set X played inside itself keeps F_XX = 0, S_XX = 0, and could be raised to level 1. So pairs with small F must really be closed (idea: use survival probability (F-xi)/(1-xi) instead of F, cost factor 1/(1-xi)).
* Bounded K for all Makers: no route found (transfer2 Section 8 gives the reason).

## 3. Progress log
* **PROVED (Lemma 1 of link2.tex, almost greedy claims).** The mixture lemma stays true if each free claim takes ANY open pair with potential >= (1-gamma) max; loss factor 1-gamma-2kappa instead of 1-2kappa, same error kappa n. The choice among these pairs may be random or made by an opponent.
* **PROVED (Theorem 2 of link2.tex, need and randomness together).** Fixed partition into b classes. Labels = rounded needs omega(D-c)/kappa of a vertex towards each class, one relabelling per turn. Free claims (x, R): x any vertex, y uniformly random among the open partners whose label makes the pair almost maximal.
  Then (N) holds surely with error kappa n for all (vertex, class), and (R) holds whp for all but O(polylog(n) n/theta) partners v of each u, with the INDIVIDUAL survival numbers pi_wv. Uses Lemma 3(b) of transfer2/transfer.tex as a black box, and a box game lemma (proved).
  Assumptions: degrees <= C0 q; b, kappa, eps constant; theta >= sqrt n (ln n)^(b+3).
  GAP to the target: nothing is said about sum pi_wv compared with P's prediction. That is now a deterministic question.
* Test of Lemma 1: `check_alm.py/.txt` (60 random tiny games per mode, random and worst allowed choice: Psi never grows; control that ignores the potential: grows in 41 of 60). NUMERICAL.
* **PROVED (Proposition 4 of link2.tex): the proposed rule LOSES for every 2 < beta < 8/3.** Rule Q: after a play (w,y), w fast, every free claim is wy' with y' uniform among the open partners of w in the class J whose need potential is within a factor e^(-kappa) of the largest one; pairs of two fast vertices of the same window are closed by force.
  Assumptions: loss factor a <= rho/2 with rho = (1 - 3 beta/8)/8; h = kappa/omega (claims per unit kappa of the exponent) with q ln n << h << n; Breaker is even told the fast vertices of a window; Maker needs 2 windows, O(h) stars, o(n^1.5) turns, level changes o(1).
  **Maker's plan.** P: rho*n vertices of J that are not played. Pump with stars of level 1/10: (A) all of J\P until it is almost kappa needier than P; (B) only T1, |T1| = (1-3 rho) n, until T1 is almost kappa needier than T2 = J\P\T1. In (B) the claims are shared by T1 and T2 but only T1 is played, so T1 rises above P by more than kappa and P drops out of the
  allowed set. (C) a star w of level 1/2 with leaves in P: its claims (3 beta/8 n < |T1|) all go to T1. In a second window the same with a centre u in P. Then uw is open and has 2(q/2+1) > q threats. P (uniform claims in J) predicts S_uw = 1-3 beta/8 < 1/4.
  Reason: need decides WHERE the claims of the star go, and Maker raises the star exactly where there is little need. So (N) by need-first claims and (R) conflict: not through chance (Theorem 2) but through the choice of the place.
* NUMERICAL (`pump.cpp`, `pump.txt`, real boards with all pairs, one seed each): n = 20000: rule Q loses at beta 2.1 (h/n .1) and 2.3 (h/n .05), last pair 1.005 q; at beta 2.1 with h/n .05 the noise is as large as the gap and only .71 q is reached. Controls: uniform claims in J .22 q; claims at vertices of the same need as the played leaf: the star is closed to P at degree 19 of 103.
  Rule 3 (the star's own need included in the potential, as in Theorem 2) also loses when the pumping is doubled: n = 14000, last pair 1.012 q. Pumping uses a large share of the game there because h/n is large; in the limit it is o(1).
* **Idea for a repair (HEURISTIC):** labels = coarse class + rounded need; the claims of a play (w,y) go from w to vertices with the SAME label as y, not to the neediest. Then the sum of e^{need} still does not grow (a claim lowers the potential of a vertex about as needy as y), hidden halves cost only one label step kappa^2 n/ln n for each halving, together O(kappa^2 n),
  and the survival numbers of w depend on y only through its label. Trouble: labels with fewer than about q open partners of w (depletion); very small needy groups cannot be served by the star at all (1 claim per star, need q), they must be served from the other side (y x centres), as in P.

* **CAVEAT on Proposition 4:** rule Q has no cleaning (closing of pairs with almost q threats). With only two stars, cleaning stops this Maker, as in transfer/obstacle.tex. To beat cleaning Maker needs sigma*n stars w open to P. PLAN (HEURISTIC, not proved): repeat the cycle pump (A), (B), a batch of c h stars of level 1/2 on P, then
  equalise all needs by small stars; about n/h cycles use a constant share phi of the game and give sigma = const(rho)*phi > 0, independent of kappa and h. Then for a late centre u in P all sigma*n pairs uw become dangerous at the same time, more than kappa' q per turn can close.
* **The repair "same need label, no memory" also loses (HEURISTIC, hand calculation).** Three sets A_u, A_w (small), R (rest). Play R+A_w until A_u, hit but not played, is one label lower. Star w on A_w: claims miss A_u. Play R+A_w: over-service by the factor a lowers their need by one label (h/a claims per vertex), so all three labels agree again. Play R+A_u: A_w drops one label. Star u on A_u: claims miss A_w.
  So S_uw = x_u + x_w > 1 for beta < 8/3. Labels must have memory (vertices once separated stay separated), as already said in transfer/obstacle.tex.
* **PROVED (Theorem 5 of link2.tex, Section 4): a rule with memory and boundedly many classes works for fast stars against one class of small level.** Situation: V = W + J, W (centres) known, Maker plays only W x J, levels in J at most delta, H = O(1) blocks, per block at most kappa1 n centres are played and each y in J at most kappa1 n/q times.
  Rule M: free claims of (w,y) go to w x (current class of y), uniformly; at block ends classes are split by the rounded need; classes are never merged. Then whp (a) every centre gets all its claims; (b) all but mu n vertices of J get (1-eps') need - eps' n; (c) all but O(n ln n) pairs of centres have at most (1-zeta+eps) q threats, for ANY hidden choice of leaves.
  The trouble with tiny classes disappears because the mesh is a small constant (not 1/ln n): sum e^need does not grow, so only a share mu of the vertices can have a need above ln(1/mu) units. So (N) holds for all but mu n vertices, not for all.
  NOT covered: plays inside J, leaves of large level, centres as leaves, the mu n needy vertices, the O(n ln n) exceptional pairs.
  Why it is true: with I = (1/n) sum p_w p_u, every play has dS <= -d phi(I), phi(I) = sqrt(zeta^2+2I/beta), so S <= phi(1)-phi(0) = 1-zeta. The leaf's class alone enters, not which vertices of the class Maker takes. Splitting a class changes neither S nor I.
* NUMERICAL (`check_M.py`, `check_M.txt`, n = 20000, two rows of the board, real random claims): rule M gives at most .776, .633, .520 q at beta 2.1, 2.3, 2.6 (1-zeta = .782, .639, .520). Controls that must fail do fail: classes without memory 1.36, 1.15 q at beta 2.1, 2.3; leaves of one star chosen among the open partners of the other .97 q
  (these are the exceptional pairs). `pump 4` (rule M against the plan of Proposition 4, n = 6000): 0 threats, but at this n the classes are smaller than q, so it says little.

## 4. Status at the end
* The target theorem (T) is NOT proved, for no beta0 and neither for P nor for P'(K). No new bound for q*(n).
* (R) for one fast star against one class: settled in this form. Need-first claims lose (Proposition 4, without cleaning). Claims in the class of the leaf, with memory and constant mesh, work (Theorem 5) if W is known, all plays are W x J and levels in J are small.
* Open, in the order I would try: (i) Theorem 5 with W chosen anew in each block (a former centre becomes a member of J with large level; then p_w p_u is not enough, both ends make claims); (ii) the mu n needy vertices: serve them from their own side; (iii) cleaning of the O(n ln n) exceptional pairs, at most O(ln n) per vertex, as in transfer2;
  (iv) more than two classes of levels: a potential for P that replaces phi(I); without a winning rule of P for the full game this has no content; (v) Proposition 4 against rule Q with cleaning.
* Where a referee should look first: Theorem 5(c), the main inequality and the order of the constants (tau after B and H); then (cnt) and phase (B) of Proposition 4; then the use of Lemma whp(b) of transfer2/transfer.tex in Theorem 2.

## 5. Files and commands
* `two_stars.cpp/.txt`: `g++ -O3 -o two_stars two_stars.cpp`, no arguments, 90 seconds.
link2.tex / link2.pdf (`pdflatex link2.tex` twice); check_alm.py > check_alm.txt; pump.cpp (`g++ -O3 -march=native -o pump pump.cpp; ./pump rule n beta h/n a seed [t1 t2 [pump factor]]`, parameters of each run in the lines `##` of pump.txt, up to 100 s); check_M.py > check_M.txt (8 s).
