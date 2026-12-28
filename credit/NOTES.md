# credit: a transfer theorem in which Breaker gets credit for forced claims

../link3/link3.tex proves: a winning rule in the model L gives the bound in the real game. There S counts F_kj also for pairs kj that have a common Maker neighbour (rho_kj = 0).
Aim: the same theorem with S' = sum over k with rho_kj > 0 only.

## Remarks at the start (HEURISTIC)
* Why link3 does not do it: for fixed u the sets N(u) cap G_v depend on v, and the union bound then allows about sqrt(n) ln n exceptional partners v of one u, more than Breaker can close in one turn at u.
* Counting all of Maker's edge sequences (entropy n^{3/2} ln n) against deviation probabilities e^{-c q} per pair suggests at most O(n ln n) exceptional pairs in the whole game (sets E_i with small overlap needed).
* Possible repair: do not close the pair uv, but remove the deviation: claim up to eps q open pairs wv, w in N(u) cap G_v (compensation inside the row of v). One deviation of a row can make many pairs (u',v) exceptional at once if the N(u') overlap; compensation in the row of v repairs all of them together.
* A jump: one Maker edge zv removes all w in N(z) cap N(u) from the sum at once.

## Plan (2026-12-28, first minutes)
1. Find by hand how much Maker can really gain by removing already closed pairs from the model sum (one turn; sqrt(n) polylog turns; whole game).
2. Choose the repair (closing uv / claims in the row of v / delayed credit) from what 1. shows.
3. Write credit.tex: model L', strategy, proof, referencing link3 lemmas word for word where unchanged.

## First observations [HEURISTIC, to be written out]
Write D_v(A) = |A cap U_v| - sum_{w in A cap G_v} F_wv.
* (T1) "Late neighbourhood": fix a set W of size q. For a constant share of all v, Maker plays edges zv with N(z) cap W = {w}, where wv is ALREADY claimed by a free claim. Every such edge removes F_wv
  from the model sum and forces nothing. After c q edges at each v the closed part of W is gone from G_v, D_v(W) >= c' q for a constant share of all v. Then N(u) := W is built in q turns: (u,v) is exceptional for c''n partners v.
  So "few exceptional partners" is false with credit, and a Breaker who only follows the model loses a constant times q. The repair must watch sets W BEFORE they are neighbourhoods.
* Entropy count: disjoint exceptional pieces v x (W \ Y_v): at most C n ln n in the whole game. Each can be repaired by claiming all of v x W (C_0 q claims): all together C n ln n / kappa turns << n q. So repairs are affordable if they may be LATE.
* (T3) Jumps: one edge zv makes up to C q vertices u exceptional for v at once (U x W complete, N(z) = closed part of W plus a mask of open partners). Late credit (delay o(1) in model time) makes jumps harmless.

## Save 2 (2026-12-28): everything found so far, before any further work
Notation: D_v(A) = |A cap U_v| - sum_{w in A cap G_v} F_wv (real minus model WITH credit); C_v = pairs at v closed by free claims.

### Q1. How large can the deviation real - model get for one pair (u,v)? [HEURISTIC; short counts by hand]
* One turn, one pair: up to a constant times q. Play zv with N(z) cap N(u) = N(u) cap C_v: all these pairs leave the model sum, none is a real threat, D_v(N(u)) jumps by sum of F over N(u) cap C_v.
  Preparing such a z costs c q turns and serves only O(ln n) vertices v (union bound over N(z)).
* One turn, many u at once: if U x W is complete (|U|,|W| ~ q, cost q^2 = beta n edges, once for all v), the same edge zv makes ~q vertices u exceptional for v. A mask (further neighbours of z that are open to v)
  makes real and booked number of threats at zv equal, so Breaker has no spare claims in that turn. Closing all uv needs ~q > kappa q claims.
* No preparation at all: W fixed, each z has ONE neighbour in W; v plays z with wv in C_v. Each edge removes F_wv from the model and forces nothing. After c q such edges at each v: D_v(W) >= c' q for a constant share of all v.
  Then N(u) := W in x q turns: (u,v) exceptional for c''n vertices v, while Breaker closes only kappa q * x q = kappa x beta n pairs at u. So link3, Lemma few, is false with credit. Cost c n q edges (a constant share of the game).
* sqrt(n) polylog turns: W x V' already prepared as above, then the late neighbourhood needs only O(q) turns. So the whole damage appears inside such a window. A queue comes too late.
* Entropy bound: disjoint pieces v x W_i with bias eps q: at most C n ln n in the whole game.
Consequence: with S' in the winning condition the strategy of link3 fails; a proof would have to watch all sets W before they are neighbourhoods (OPEN, not claimed impossible).

### Design of the theorem [proof planned, every step gone through once by hand, NOT yet written: status OPEN until credit.tex has it]
* S has two roles. (1) Bound for the number of threats (winning condition S <= 1). (2) Amount taken from the budget. Q1 shows: credit in role (1) is not real. Credit in role (2) is real: Breaker pays only for
  threats that exist, and each paid threat closes an open pair of two rows.
* Model L^c: symmetric credit numbers r_ij in [0,1], start 1; w_i(R) = sum m_j F_ij r_ij; S_ij without credit, but in each of B colour classes of the plays at i: min(F-mass, mass with rho_kj > 0).
  Step ij,h: Maker names the threats that are paid, b = b_i+b_j <= S_ij; budget f = beta(1-b) m_i m_j h (link3: beta(1-S)m_i m_j h). P_x = mass of paid threats at x, C_x = total fall of w_x by lowering r.
  Condition (K): P_x - C_x <= tau for every cell x (threats paid after w_x <= tau are not counted). Maker may lower r at any time.
* Translation: normal vertices r_xy = 1[no common Maker neighbour]. "Special" vertex x: real row exceeds model row by eps_0 n, or P_x - C_x > eps_0; only O(sqrt n ln n) of them (union bound over all edge sequences,
  labels and rounded p: n q ln n + n polylog bits against e^{-c n} for each row). From then on r_xy is not set to 0 by common neighbours; each paid threat at x is credited exactly, spread over the class of the partner
  (rest to other classes if the class is empty). r stays symmetric: special x are only O(sqrt n ln n) entries of other rows. Pairs of two special vertices are left out of the special rows.
* Then threats never raise the potential exp(omega * sum_l D_x(l)^+) of a special row. So link3, Lemma rowb part (A) with irregular pairs and counter r_x is not needed. kappa q claims at the worst special row suffice.
* link3 Lemmas block, wt, three, low, noexc: unchanged. few: without irregular pairs, with colour classes. rows: two kinds of special vertices.
* Test to be written: criterion (A),(B) of paper/theorem2.tex implies (H^c)_beta (proof of labels, Theorem finite; the term beta N(M)M' of (V2) disappears because of the credit). Would give 1.462 again.

### Tried and dropped
* Delayed credit (rho as it was some time ago): easy to prove, but useless for fast vertices: a vertex that plays z_1, z_2 with the same N(z) inside the delay gets no credit.
* Closing or repairing with potentials over all sets W (learning): seems possible for plays with few common neighbours, but becomes unmanageable for late W together with a hidden set of rows. Not needed for L^c.

### Next steps, one at a time
1. credit.tex: model and theorem statement. 2. strategy. 3. lemmas. 4. special rows. 5. the test criterion. 6. the example of Q1 as a proposition.

## Save 3: credit.tex, Section 1 (model L^c, statement of Theorem 1, comparison with L) written. Theorem 1 status: OPEN until Sections 2-4 are written.

## Save 4: credit.tex, Section 2 (strategy, Lemma turn: legality of the step, accounts, number of claims) written. Next: Section 3 (probability lemmas), Section 4 (special rows, end of proof).

## Save 5: credit.tex, Section 3 written. Lemma own (each pair has its own time), few special vertices (two cases: heavy, overdue), few exceptional partners. Each step written; to be re-read. Difference to link3 found while writing: labels, F, row claims now depend on the random claims (rule sees b), so the union bounds go over encoded records of the vertices (n^{O(1)} per vertex), not over functions of the edges.

## Save 6: credit.tex, Section 4 written (low, noexc, row bound, end of proof). Theorem 1 [(H^c)_beta => q* <= (sqrt beta + o(1)) sqrt n]: every step is now written down; status PROVED (own re-reading still to do, no independent check). Next: Section 5, test criterion of theorem2 for L^c.

## Save 7: credit.tex, Section 5 written in full. Theorem 2 [(V'_{beta0}) => (H^c)_beta for beta > beta0] and corollary: criterion of theorem2 => (H^c)_beta for beta > 40000000/18725949 = 2.1361, so 1.462 comes back through the credit model (L itself: only 2.92). Status PROVED (one careful own pass; certificate table of theorem2 is cited, not re-verified here). Next: Section 6, the example of Q1; then re-reading of Sections 2-5.

Check (NUMERICAL, exact checker of the certificate): cert/verify.py re-run with its default grid, output: see next line.
cells 19200  sup A <= 0.9997049   sup B <= 0.9997049
CERTIFICATE VALID

## Save 8: credit.tex, Sections 6 (Proposition: late neighbourhood, one step short) and 7 (status, weakest points) written.
Proposition late [PROVED, conditional on a position]: from a position in which Maker has removed the closed pairs of W x V', |W| = xq edges at a fresh vertex u give gamma n/2 partners v with real - booked (S') >= gamma^2 q/2, whatever Breaker claims.
That Maker can reach the position: HEURISTIC. Transfer theorem with S' in the winning condition: OPEN.
Next: re-reading of all sections with the list of delicate points.

## Correction: the first form of Proposition late was vacuous (|W cap U_v| >= gamma q and |W| <= gamma q/(8 beta) exclude each other). Now separate constants: |V'| >= c n, |W| = x q, x <= c/(8 beta), |W cap U_v| >= gamma |W|; result: c n/2 partners with deviation >= gamma^2 |W|/2. PROVED (conditional on the position).

## Save 9: re-reading of Sections 2-4 and 5 done once. Corrected: a constant in Lemma rowb (C), the moments at which e, w are taken in Section 5, wording. Added: delayed credit / exceptional cells / margin do not repair S' in the winning condition (same proposition).

Check (NUMERICAL): 200000 random cases of rule (r2): A_x after - A_x before <= 0 (up to rounding), credit complete whenever the mass is sufficient; account units: each paid threat raises nP by 1 at both ends.

## Final status (2026-12-28), replaces the status lines above
* PROVED (all steps in credit.tex, checked by the author only): Theorem 1: (H^c)_beta => q* <= (sqrt beta + o(1)) sqrt n. Theorem crit: (V')_{beta0} => (H^c)_beta for beta > beta0.
  Corollary: (H^c)_beta for beta > 2.1361, so 1.462 again (uses the certificate of paper/theorem2.tex, checker re-run). Proposition late (conditional on a position). Proposition compare.
* OPEN: a transfer theorem with S' in the winning condition (neither proved nor refuted). (H^c)_beta for beta <= 2.136. Whether 1.452 (paper/theorem3.tex) can be obtained in L^c: not examined.
* HEURISTIC: that Maker can reach the position of Proposition late against a Breaker who follows the model (cost: a constant share of all edges).
* FAILED / dropped: delayed credit, spreading the credit over classes for ALL rows, asymmetric credit numbers (they destroy sum m_k fall(w_k) = m_x fall(w_x)), potentials over all sets W.
* Suggested next step: look for a better rule in L^c (the budget is now the true one), starting from paper/theorem3.tex.

## Check by a second AI agent
Theorem 1 (transfer for L^c) and Theorem 2 (the criterion of paper/theorem2.tex gives (H^c)) re-derived step by step, starting with the points named as weakest: no gap. The criterion was compared with its source, and cert/verify.py passes. Proposition `late` (why the credit is not real in the winning condition) is correct as stated; that Maker can reach its position is HEURISTIC.
Own board test of the paid-threat account: `account_test.cpp`, `account_test.txt`.
