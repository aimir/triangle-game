# Referee report on calib/calib.tex and on the plan in calib/NOTES.md

Written by an AI agent. No person has checked it.
Labels: PROVED (full argument here, or re-derived line by line) / DERIVED (argument given here, not checked by a second reader) / NUMERICAL / HEURISTIC / OPEN.
Units as in the notes: beta = q^2/n, zeta = sqrt(1-2/beta), levels in units of q, S in units of q. O(x) = open partners, N(x) = Maker neighbours, C(x) = closed to x. h(s) = s - s^2/2.
"Special" vertices: vertices with an atypical row. L = |X1|/q for a set X1 of rows.

## 0. Verdict in short
* calib.tex: no error found. Theorem 1, Remarks (1)-(4), Corollaries 2-4: PROVED (re-derived). Remark (4) is true but too weak for two of the uses the plan has in mind; Theorem A below repairs this.
* Plan: I did not find a Maker strategy that beats it. I found one step that is FALSE as written (single row tests against type cells only: steps 3b and 5, attack B1). It makes S at a linear number of pairs of one row wrong by up to about .6, within q turns, before any kill can react. It is not a win for Maker in my searches, and it can be repaired by more tests (Theorem B).
* The point marked OPEN in step 4 (passive forced claims) can be closed: DERIVED proof in Section 4, for all sets of at least C q (ln n)^2 rows. For about q rows the statement is false, also with the test (NUMERICAL, passive.cpp).
* Most dangerous open point: the hypothesis itself (S <= 1 - eta in the group model for every finite plan, with one eta). For the bridge, the most dangerous point is the handling of single rows in short time intervals (Section 3, B1, and M1 in Section 5).

## 1. calib.tex, line by line (PROVED)
1. e_t is open before turn t, so G_t(e_t) >= m_t. Right. The free claims are open at the moment when they are chosen, so they were open before the turn: v >= m_t. Right.
2. The other claims of the turn only remove pairs. After the turn every open pair has G_t >= v, because the f_t smallest open pairs were taken. So m_{t+1} >= v - delta_t. Right, also for ties, also if other claims come before or after the free ones.
3. Constants. |Delta| <= a <= 4q (f <= q, |F| <= 2, omega <= 1). |u| <= (1+gamma) kappa a <= 2 kappa a <= 8c <= 8/23. e^u <= 1+u+u^2 and |e^u-1| <= (e-1)|u| < 7/4 |u| for |u| <= 1. u^2 <= 4 kappa^2 a^2 <= 16 kappa^2 q a. delta_t <= 2 * 7/4 * 2 = 7 (times kappa sum kappa lambda a). 16 + 7 = 23. All right.
4. Changing f_t. The bound used is omega_t f_t (v-m_t) <= q (v-m_t) with v-m_t >= 0. So the factor in front of m_{t+1}-m_t is always q and the sum telescopes. f_t = 0: nothing changes in Phi, m does not fall. Right. The same holds for any weights with omega_t f_t <= q; omega_t may depend on e_t.
5. End: q m_t <= 2c Phi_t, so Phi_t <= 1/(1-2c) <= 23/21 < 2. The symmetric family is used only for G = 0 at the start. Right.
6. Remark (3): right. The class must be fixed before the free claims are chosen, and it may depend on e_t. The open set shrinks in the other turns, so m of a class does not fall. Remark (4): right.
7. Corollary 2: number of functions n^k M^n 2^{kM} for given k, sum of weights <= 1/2, ln(2/w) as stated, A_F <= kn + k Lambda q^2, 46/200 < 1/4, K as stated. The term k(M + ln n) q/c is o(kn) because q ln n = o(n). Right. Corollary 3: right (1+25c <= (1-25c)(1+100c) exactly for c <= 1/50). Corollary 4: right (N of size Lambda q costs q ln n * q, which is o(q n/ln n)).
Remarks: (i) for c = 1/23 the bound says less than the trivial |Z_F| <= A_F; it has content only for smaller c. (ii) In Corollary 2 c does not depend on M. So one rule serves all M at once (weights 2^{-M}), only K depends on M. The plan needs this, because M is known only later. (iii) If the rules of Corollaries 2 and 3 and more tests are wanted together, it must be ONE potential for the union of the families. This costs nothing.

NUMERICAL (own programs; Phi <= 1 + q m was tested after every turn and never failed):
| program | family | n, q | c | largest abs(Z)/bound |
|---|---|---|---|---|
| thm_vertex.cpp | all pairs of 20 random sets, 5 Makers, f = q / random / 0 in blocks, 3 kinds of weights, up to 60 other claims per turn | 300, 25 | .0434 ... .005 | .60 |
| same | all pairs of 24 or 16 random sets | 1000, 45 and 1400, 53 | .01, .004 | .69 |
| thm_types.cpp | ALL pairs X, Y of unions of 4 types, 4 Makers, also 2 classes of turns | 3000, 78 | .02 ... .002 | .66 |
The Maker who always plays the pair with the smallest G in a target set is among them. Example: n = 1000, c = .01: |Z| = 111636, A = 568404, bound 162638.

## 2. Theorem A: functions that change in time (PROVED, repairs Remark (4))
Remark (4) adds max_e sum_F kappa lambda_F |F_{t+1}(e)-F_t(e)| to delta_t. If in every turn SOME function of the family jumps, this gives an error q * (number of turns), which is too much. The cost can be charged to the function that jumps.
**Theorem A.** Let F_t be known before turn t, |F_t| <= 2, V_F = sum over t of max |F_{t+1}(e)-F_t(e)| over the pairs e open after turn t. For 0 < c <= 1/78 Breaker has a rule with
 |Z_F| <= (q/c) ln(2/w_F) + 39 c A_F + 2 q V_F for all F at all times.
Proof. lambda_F = w_F exp(kappa Z_F - gamma kappa A_F - 2q kappa V_F), gamma = 39c, G_t = sum kappa lambda_F F_t, same rule. Let rho be the change of V_F, so rho <= 4. u = kappa Delta - gamma kappa a - 2q kappa rho, |u| <= 16c < 1, u^2 <= 32 kappa^2 q a + 32 q^2 kappa^2 rho. The new lambda is at most 1.5 lambda. So q delta_t <= sum kappa lambda a * 7c + sum kappa lambda rho (7c + 1.5) q. Together the coefficient of kappa lambda a is 32c + 7c - gamma = 0 and that of kappa lambda rho is q(32c - 2 + 7c + 1.5) <= 0 for c <= 1/78. The rest is as in calib.tex.
Numerical test: thm_moving.cpp, one vertex enters or leaves a set after every turn, also chosen by an adversary; the invariant held.

## 3. Attacks
For every attack: strategy, cost, what Breaker does, effect, verdict. eps3 q = Breaker's share for repairs. Killing a row costs at most n claims, that is n/(eps3 q) turns.

### A. Passive forced claims (attack a of the task)
**A1. Disjoint stars.** x_1..x_r, each plays b q partners; then all partners k in N(x_i) play only y in C(x_i).
* Cost: r b q turns, then as many turns as Maker likes. r can be n/(b q) with disjoint stars.
* More generally a set X1 of L q rows: a vertex k has t = |N(k) & X1| of about beta b L partners in X1 and needs y in the intersection of t closed sets. For random rows this exists as long as (1-H)^t n >= q, so for L up to order ln n. Clusters of s twins (complete s x bq blocks) are possible only for s <= C (ln n)/c, by Corollary 3.
* NUMERICAL (passive.cpp, real board, all threats answered): n = 5000, q = 103, |X1| = q: passive claims at X1 are 0 to .002 of the typical number. With |X1| = 12 q: .004 if free claims are random, .28 if the claims at k follow the test J(k,y) = |N(k) & X1 & O(y)|. So for n in this range Maker can avoid almost all passive claims even at a quarter of all rows. The asymptotic statement needs t H >> 1, that is |X1| of at least 100 q.
* Effect on S: rows of X1 are more open than the group model says. NUMERICAL (hidden.cpp, PAS=1: a row that NEVER got a passive claim, all other rows as in the model): S at pairs of such a row with groups of mass >= .01 stays at most 1-zeta, in about 10^6 plans at beta 2.02 and 2.1. A reason: inequality (1) of pair.tex uses only claims caused by the two rows' own plays.
* Kill: the shortage of passive claims at a row grows at most as fast as the model rate, C n |I|/(n q) in |I| turns. C q (ln n)^2 rows are killed in C n (ln n)^2/eps3 turns. In this time the shortage grows by O((ln n)^2/(eps3 q)) n = o(n).
* Verdict: FAILS. It works for about q (up to q ln n) rows, not for more, and gives no win even there.

**A2. Fresh closings.** In every short window first close the pairs (x,z), x in X1, z in Q(x), then let N(x) play into Q(x). A test J that is frozen at the start of the window does not see it. So passive claims at X1 can be avoided for ever against frozen tests, for sets X1 below eps n (for linear X1 step 3 excludes it). Verdict: works against frozen tests, FAILS against the current J_t (Section 4). J_t changes in time, so Theorem A or a careful use of Remark (4) is needed.

### B. Fast sequences (attack b)
**B1. Hidden special set.** This breaks the text of the plan (3b for single rows; 5: "single row tests keep the error small").
* Position: a cell G of vertices k and a cell Y' = B + B'' of vertices y (B a linear set). Typical k in G are open to a share H of Y', spread evenly. A set A in G of only C q vertices has the same coarse numbers, but its open partners in Y' are (almost) exactly B, |B| = H |Y'|. An eps-regular partition cannot see A, and it has no reason to split Y'.
* How Maker makes A (DERIVED, for a cell G x Y' that is closed by direct plays): typical k in G play evenly into Y'. He takes 2Kq vertices k and lets them play the same number of partners, but only in B''. By Corollary 2 at least K q of them get their claims in B''. So the calibrated rule itself produces A. Cost a K q^2 = a K beta n turns. For cells that are closed by threats I do not know whether A can be made; the search below allows it, so it is generous to Maker.
* Strategy: one vertex x plays only partners in A. Cost: at most (1-zeta) q turns.
* Breaker with tests of row x against type cells: his claims at x go to all of G. A share |A|/|G| = O(q/n) of them hits A. So |N(x) & O(y)| = b for ALL y in B, instead of H b. Row x now has a linear number of atypical pairs. The kill needs n/(eps3 q) = q/(eps3 beta) turns, more than the whole star of x lasts.
* NUMERICAL (fastrow.cpp, n = 40000, q = 290, beta 2.1, H = 1/2): tests against cells only: x plays 158 vertices of A (b = .545), |N(x)&O(y)|/q = .545 on B, 0 on B'', typical .272.
* Effect on S (hidden.cpp: group model with the pair rule, then x as above): at beta 2.1 the largest error of S is .59; with a row that also never got passive claims it is .70 (S = .713 instead of .018). So the error is a constant. (With the direct construction above and H = 1/2, b = .545 the first part of S alone is wrong by .27.)
* Is it a win? NUMERICAL: no. The largest S with hidden partners found is 1 - zeta, the value of a single star (.7818 at 2.1, .9005 at 2.02, .5918 at 2.4), and clearly less if |N(y)&O(x)| >= .1 is required (.722 at 2.1). About 10^6 plans, 3-6 groups. With all three helps for Maker together (hidden partners, loaded partners, no passive claims before), |N(y)&O(x)| >= .02 and groups of mass >= .005: .767 at 2.1, .8625 at 2.02. Even if the hidden partners cause no threats at x at all (NOF=1; this is excluded by the repair of atypical pairs xk) the search, also started from plans made by hand, gives only the star value. No proof. The searches are short (some 10^4 to 10^5 plans each) and use one tiny row x with at most two cells.
* Repair (Theorem B): test row x also against patterns. With 300 random samples of 6 vertices y the same Maker gets 4 plays inside A instead of 158 (fastrow.cpp).
* Verdict: step 3b/5 FAILS as written by a constant amount; no win found; REPAIRABLE.

**Theorem B (fast rows, no exceptions; DERIVED).** Divide the game into intervals of n (ln n)^C turns; there are at most q/(ln n)^C of them. For every x, every interval I and every set P of at most s vertices with a pattern on it, take the function 1[one end is x, the other end k has at the START of I this pattern of open pairs to P], 0 outside I. These are n^{O(s)} functions, each known before it is used, V_F <= 4. So for every x, every interval and every pattern class A: due_I(x,A) <= (1+O(c)) |A & O(x)| + O((q/c) s ln n) = (1+O(c)) |A & O(x)| + o(n).
Consequence: let B = B_x be any set of at least eps n vertices. By regularity at most eps' n vertices k of a cell have |O(k)&B| > (H+eps)|B|. A random sample P of s = C(eps, eps') vertices of B recognises all but a small share of these k (count both N(x) and the claims at x, then fix a good P). Hence x plays at most (eps' n + o(n))/(eta q) = small * q of them in I. A row that is active in many intervals can add up such errors; it is flagged when the sum passes eps and killed within one interval. After the start of I the sets O(k) only shrink, so |N_I(x) & O(y)| exceeds the typical value by at most a small multiple of q, for all but few y. This holds for EVERY row. (Remark (4) is enough here: all jumps happen at the q/(ln n)^C interval ends and cost O(q * q/(ln n)^C) = o(n).)

**B2. Prepare k, play xk at once, prepare the next one.** N(k_i) inside O(x) (many threats) or inside C(x) (no threats).
* Cost: a q turns for each k_i, a b q^2 = a b beta n turns for one row x.
* Breaker: N(k_i) is atypical for few other vertices x' (Theorem B for the row k_i), so the pair (x,k_i) is one of at most eps2 n atypical pairs at k_i. It is claimed while k_i is prepared (eps2 n << eps3 q * eps' q).
* N(k_i) typical for x, but k_i loaded: allowed. It only makes O(k_i) smaller. NUMERICAL (hidden.cpp, LOAD=1, Breaker even treats k_i as not loaded): S stays below 1-zeta.
* Verdict: FAILS.
**B3. Many rows in parallel.** r rows cost r a b beta n turns. The number of rows that are ever bad is at most C q (ln n)^2 per window (Corollary 2 with functions cut off at a time T_x that depends on the row; the choice of the T_x costs only |X| ln(n^2)). Verdict: FAILS.
**B4. Crossing a label.** Maker brings vertices k_i just below the threshold of a label ("loaded"). A play at k_i makes Breaker's own claims push k_i over the threshold. In the next turn Maker plays x k_i. The class "loaded" is always empty of open partners of x when Breaker claims. So for sharp labels cl(x,class) = 0 while due(x,class) = b q^2. Verdict: works against sharp current labels; harmless, because both labels describe nearly the same rows; but the proof must use overlapping labels (count the due of k in the core of a class, make claims in a larger class). DERIVED.

### C. Killing of flagged rows (attack c)
* Production: to flag a row by passive shortage takes at least eps q^2/t turns, t = max |N(k)&X1|. Kill: q/(eps3 beta) turns per row. In T turns: at most T t/(eps q^2) flagged rows, T eps3 beta/q killed rows. The ratio is t/(eps eps3 beta q), small unless t is of order q. t of order q means |X1| of order n, which is excluded (Section 4).
* Production by own plays: at least eps' q turns per row, less than one kill time. So Maker CAN produce rows faster than they are killed. But by Theorem B own plays alone do not make a row bad, and the total number of rows ever bad is at most C q (ln n)^2 per window. Total cost C q (ln n)^2 n = o(n^2) claims.
* Playing at a flagged row before it is killed: the row can be played to its full star. The error when flagged is eps, and by Theorem B it grows only by a small amount in the interval. So S <= 1 - eta + O(eps). No profit.
* Verdict: FAILS with Theorem B. Without it, see B1.

### D. Tiny by tiny blocks (attack d)
Corollary 3 gives for all X, Y: number of plays in X x Y <= (1+100c)|X||Y|/(eta q) + (5/(c eta)) (|X| ln(en/|X|) + |Y| ln(en/|Y|) + 3 ln n). PROVED.
* |X| = |Y| = a q: at most C(a + ln n/c) plays per vertex instead of a q. So q x q blocks cannot be filled, neither one of them nor n/q of them at once.
* Complete blocks s x bq exist only for s <= C (ln n)/c. Such twins are ln n vertices; every N(k) contains them only with weight (ln n)/q.
* Set F of L q fast vertices: degrees inside F are at most C(L + ln n/c), so o(q) for L = q^{1-o(1)}. Fast vertices play almost only with slow ones. PROVED.
* All pairs inside F can simply be claimed: L^2 q^2/2 = L^2 beta n/2 claims.
* Projective planes, cliques: they change codegrees only (values of order 1 per pair). By Section 4 the number of forced claims is right on average over every set of C q (ln n)^2 rows.
* Verdict: FAILS.

### E. Many small groups that split late, each in its own way (attack e)
Example: X = X_1+...+X_r, r -> infinity slowly, X_i plays into its own random half Y_i of Y. No finite partition shows it.
* The free claims follow: test sum_i 1[X_i]1[Y_i], cost 2^{rn}, fine as long as r q << n. So all but few X_i have H(X_i, Y_i) closed and H(X_i, Y \ Y_i) open. In a regular partition this is a cell of density 1/2.
* It would hurt if partners k of X_i formed small groups K_i that belong to X_i only. Impossible for r -> infinity: Maker's density is at most 1/(beta eta) on all pairs of large sets, so the blocks X_i x K_i (r pairs of measure 1/r^2) carry at most a share O(1/r) of the plays.
* In general: the composition |N(x)&O(y)| is the regular value for all but eps n^2 pairs, and for all but K q rows x for all but eps n vertices y (proof in Section 4, Step 0). So the finite partition is sound for pairs up to few exceptions per good row, and for single rows after more tests (Theorem B).
* Order of plays inside a time window. A vertex that is fast in a window (more than sqrt(delta) q plays) needs its own clock; then the errors sum up to O(sqrt(delta)): a row with speed s in a window has error at most delta/(beta eta) from other fast rows, it is fast in at most Lambda/s windows, s >= sqrt(delta). HEURISTIC (short computation).
* Verdict: FAILS.

### F. Pairs with S near 1 (attack f)
* f_t >= (eta/4 - eps3) q at every play if pairs are claimed before S = 1 - eta/4. With weights omega_t f_t = eta' q every play counts the same. Right.
* Number of pairs with S >= 1 - eta/2: S_xy grows only by plays at x or y. In eta q/4 turns at most 4 rows can gain eta/4 at a linear number of pairs. A good row has at most eps2 n such pairs; eps2 << eps3 eta beta suffices. Right for good rows. For a B1-row the number is linear, but in all searches S <= 1 - zeta there.
* Cells that the model has closed (H_ab = 0): there S_ab may exceed 1 in the model later. On the board about eps n pairs per row are still open. They must be claimed when S passes 1 - eta/2. Cost eps n^2 in total, time enough. DERIVED. The plan should say this.
* Nearly dead rows, |O(x)| <= eps n: safe. |N(x)| <= 1-zeta and |N(k)&O(x)| <= eps/(beta eta) for all but few k. DERIVED.
* Verdict: FAILS.

### G. Twins
z with |N(z) & N(x)| >= theta q. A play kz closes k to N(z), so |N(x)&O(k)| jumps in one turn. For given x there are at most C ln n such z (Corollary 3), so at most C ln n new atypical pairs per turn. Verdict: FAILS.

## 4. Step 4 of the plan (passive forced claims): proof for sets of rows (DERIVED)
**Claim.** For every set X1 of at least C q (ln n)^2 rows the number of passive claims at X1 is the value of the model up to eps |X1| n. So all but C q (ln n)^2 rows have the right number, also per cell and per window. (Apply it to the rows with a too large and with a too small number.)
Weights omega_t f_t = eta q. Free claims are counted with weight omega. All families go into one potential.

**Step 0 (Maker's neighbourhoods look like free claims).** For all but K q rows x: |N(x)&O(y)| * eta q = weighted number of k in O(y) with a free claim xk, up to eps n, for all but eps n vertices y. Proof: signs sigma(x,y), a random pool R of s vertices y, F(x,k) = 1_X(x) (1/s) sum_{y in R} sigma(x,y) 1[y in O(k)]. Number of functions 2^{sn} 2^{s|X|} n^{|X|+s}, so (q/c) ln <= eps |X| n for |X| >= K q. The same pool serves all x in X: the average error of the sample over N(x) and over the claims at x is small. The time T of O = O_T is chosen after the fact.
So S can be read from DENSE graphs (free claims, open pairs). The sparse regularity lemma for Maker's graph (step 2) is not needed for good rows; a regular partition of the dense graph with colours (state, time window of the claim) is enough.

**Step A.** Let J_t(k,z) = |N_t(k) & X1 & O_t(z)| at time t. The number of passive claims is P = sum over the plays kz of J_t(k,z). Test F = J_t/B, B = max J. The family is indexed by X1 only (cost |X1| ln n; plus 2^{O(n)} if cells are chosen after the fact). So eta q P = sum over free claims kz of omega J_t(k,z), up to
 (q/c) B (|X1| ln n + O(n)) + 39c * (both sums) + 2q sum_t max_e |J_{t+1}-J_t|.
The first term is at most eps q |X1| n for |X1| >= C q, because B <= Lambda q. The last one: in one turn J(k,z) changes by at most 1 + |N(k)&Q_z| + |N(z)&Q_k|, Q_z = new partners x with xz claimed in the turn. By Corollary 3, for Theta = (ln n)^2 at most C |Q| (ln n)/Theta vertices k have |N(k)&Q| >= Theta. So at most C q/ln n pairs per turn change by more than Theta, and Breaker claims them in the same turn (the claims caused by this are fewer by a factor C/ln n, and so on). Then the last term is at most 2q (nq/beta) Theta, that is C n^2 (ln n)^2, and this is <= eps q |X1| n for |X1| >= C q (ln n)^2.
**Step B.** Sum over free claims kz of J = sum over plays xk (x in X1) of phi(x,k), phi = weighted number of z with kz claimed after xk was played and before xz was closed. phi is the average over a random pool of s vertices z of functions that depend only on the times of kz and xz. As functions after the fact: n^{O(sn)} choices, and V_F = O(n). Theorem A: eta q * (sum over plays xk of phi) = sum over free claims xk, x in X1, of omega phi, up to eps |X1| n^2, if |X1| >= C q ln n.
**Step C.** The last sum is sum_{x in X1} T(x), T(x) = weighted number of paths x-k-z of free claims in the right order with xz still open at the time of kz. This is a count in dense coloured graphs. For EVERY x, a regular partition gives T(x) = sum over windows and cells of (density of the claims K_j Z_i in the window) * |claims of x in K_j before| * |O(x)&Z_i| up to eps n^2. By Corollary 2 the claims of x in K_j are eta q |N(x)&K_j| for all but K q rows, and the density of claims is given by Maker's plays in K_j x Z_i. Divide by (eta q)^2: this is the model rate beta sum_j m_j p_x(K_j) dD_{ji} H_x(Z_i). End of proof.
What I have not written out: the order inside one window (error sqrt(delta)), and the case x or z fast in the window.

**Monotonicity (PROVED, short).** Take a row of mass 0 on a given background. Let H <= H' be two solutions with the same own plays and more passive or extra claims in H. Then H <= H' stays true: in a play at k the forced part removes the same share p_k(Z) of both, and in the cell of k the free part 1-S is at least as large for H, because S <= S'. So extra claims never hurt a row; only a shortage has to be controlled. Together with A1 this suggests a safer hypothesis for the bridge: "S <= 1 - eta also at pairs of a group with a single row that gets no passive claims". Then step 4 is not needed for single rows. The search supports it.

## 5. The steps of the plan: my opinion
| step | verdict |
|---|---|
| 1 windows | right with own clocks (HEURISTIC computation in E) |
| 2 regular partition | right; use the dense graph of free claims instead of Maker's sparse graph |
| 3a | right: Maker's density is bounded on large sets, O(x)&Y is large (DERIVED) |
| 3b, all but K q rows | right (Section 4, Step 0) (DERIVED) |
| 3b/5 for the remaining rows in short time | FALSE as written (B1); right with pattern tests (Theorem B) (DERIVED) |
| repairs, eps2 << eps3 eps' beta | right; each row needs eps' q plays to get up to eps2 n new atypical pairs (DERIVED) |
| 4 passive claims | right for all but C q (ln n)^2 rows (Section 4); needs the current J_t and Theorem A (DERIVED) |
| 5 kill | the rates are right; needs Theorem B; add functions cut off at row dependent times (DERIVED) |
| 6 stability | right for rows whose density of partners is bounded by 1/(beta eta): S changes by at most (1/(beta eta)) times the L1 error, then Gronwall. NOT for B1-rows, whose partners sit in a set of measure 0 (DERIVED) |
| 7 | right; add the open pairs in cells that the model has closed |

Changes that I recommend: (M1) pattern tests for single rows, renewed every n (ln n)^C turns; (M2) Theorem A instead of Remark (4); (M3) current J_t as a test, plus immediate claims at pairs where J_t jumps; (M4) overlapping labels; (M5) dense graph of free claims for the types; (M6) state the hypothesis also for one extra row without passive claims.

## 6. What is still dangerous (OPEN)
1. The hypothesis. The bridge only transports "S <= 1 - eta for every finite plan of the group model, with one eta". It is not proved for beta near 2. The number of groups in the plan that is transported grows without bound when eps -> 0, so a search with a few groups says little about uniformity in the number of groups.
2. Single rows in short time (B1). Theorem B is new and was read only by its author. It carries the whole weight for the q (ln n)^2 exceptional rows.
3. Order of constants. eps, then c (does not depend on M), windows delta, partition size M(eps, delta), K(M), then n. I see no circle. It must be written down.
4. Everything is asymptotic. For n of a few thousand the attacks A1 and B1 are strong (passive.cpp), so tests of the full strategy on real boards of this size will look much worse than the theorem.

## Files
thm_vertex.cpp, thm_types.cpp, thm_moving.cpp (Theorem 1 and Theorem A), fastrow.cpp (B1 on one row), hidden.cpp (search for the effect of A1, B1, B2 on S), passive.cpp (A1 on a real board). Usage lines are at the top of each file.
