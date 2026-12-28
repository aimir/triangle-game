# Aimed claims of any sign: transfer to the real game (notes)

GOAL: remove the obstacle of fullinfo.tex Section 5 (pairs kj in which both cells move a lot in one window), i.e. a transfer theorem for rules F_ij = F*(theta_i,theta_j) without the sign condition (mix), down to the real game.

## Plan (first minutes)
1. Question first: can blocked pairs be dropped from S_ij in L^c? Real game: Lemma block (link3, Lemma 2) says that no open pair is blocked, so blocked pairs are never real threats. What must be re-proved: Lemma few (number of exceptional partners) and Lemma noexc (no 3eps-exceptional open pair) for sums over UNBLOCKED w only.
2. Idea (HEURISTIC at this point): "blocked(w,v)" is a function of the window histories h(w), h(v), where h(w) = the windows in which w was fast. h has O(1) many values (windows are of constant length delta) and changes O(1) times per vertex. So treat h(w) as part of the label in the definition of "exceptional". The union bound survives (records of O(ln n) bits). This is the difference to the credit factor 1[rho>0], which needs about n bits per vertex.
3. New difficulty: h changes at once and as often as Maker wants (labels change only once in P turns). Repair: a second queue for 2eps-exceptional pairs; only O(sqrt n polylog) pairs can enter it in O(sqrt n polylog) turns, because each vertex w has only O(q) neighbours u.
4. Then the transfer for general F*: for unblocked pairs min(gain) <= chi in each window, so the error of ln F is O(chi+eps) uniformly.
5. Then add separate claims on the played pair and paid threats; then more general F.

## Save 1: result of the hand analysis (all steps gone through by hand, NOT yet written: status OPEN until aimed.tex has them)
* Blocked pairs CAN be dropped from S_ij. Precisely: pairs with both gains > chi in one window are closed on the board (step 4); pairs with both gains > 2chi are not counted in S, in between a linear weight gamma.
  Reason: gamma_wv is a Lipschitz function of the window record a(w) = (activity of w in window r)_r, for fixed v. a(w) has O(ln n) bits, so the union bound (few exceptional partners v for each u) survives.
  "Exceptional" is tested for ALL Lipschitz functions of (label of w, a(w)); so nothing jumps when v becomes fast.
  Growth: to raise the deviation of (u,v) by eps q within T = O(sqrt n ln^2 n) turns, N(u) must receive activity >= c q in that time. All activity in T turns is O(ln^2 n), degrees are O(q), so only O(ln^2 n) vertices u and O(ln^4 n) pairs are concerned at any checkpoint: they are claimed at once.
* No sign condition is needed: for a pair that still counts, min(gain_x, gain_y) < 2 chi in every window, so the errors of ln F add up to O(K A (eps + chi)), uniformly.
* F need not be a fixed function. It is enough that the aim t_x(.) of a claim is a Lipschitz function of finitely many features of the partner.
* Third cells may move and claim too (activity alpha_x of any cell, sum m_x alpha_x <= C mu): the bound B on row claims per turn is met by a cup game (always serve the largest pending claim; pending exponent O(ln n / sqrt n)).
  So F may depend on features built from Maker's PRESENT densities (also of the neighbours), and on global numbers.
* The scale condition of fullinfo (K C/tau0)^{d+2} <= 1/xi can be replaced by 10 Lambda C xi0 <= 1 ("worn out" pairs: F < xi1 and one end active since then are closed on the board).
Plan of aimed.tex: 1 game G, 2 corollaries (fixed F* of any sign; static criterion for F*(present densities); test beta > 4), 3 model L^+, 4 G => L^+, 5 L^+ => real game, 6 answers and status.

## Save 2: aimed.tex Sections 1 (game G, main theorem as a claim) and 2 (corollaries: fixed F of any sign; static criterion (M)_beta; test beta>4) written. Main theorem still OPEN until Sections 3-5 are written.

## Save 3: aimed.tex Section 3 (model L^+) and Section 4 (G => L^+) written in full. Status: written down completely, to be re-read. Section 5 (L^+ => real game) next.

## Save 4: aimed.tex Section 5 (L^+ => real game) written in full. All steps of the main theorem are now written down. Next: re-reading, Section 6 (answers, status), numerical sanity checks.

## Save 5: Section 6 (answers, limits, status) written; aimed.pdf compiled. Lemma jars: a gap closed (a jar may be emptied for lack of a pair). Next: slow re-reading with a list of delicate points; numerical checks.

## Save 6: re-reading done once by the author (Sections 1-6), final statuses
Changes found by re-reading: reachable densities in (M)_beta; Lemma jars (emptied jars); Lemma noexc made simpler. All activity in T = O(sqrt n ln^2 n) turns is O(ln^2 n), so NO open pair gets from eps to 2eps. The step of the strategy that claims 2eps-exceptional pairs, and the count of O(ln^4 n) pairs in Save 1, are not needed and were removed.
* PROVED (written in full, by hand, one author, NO second reader; rests on cited lemmas of credit.tex and link3.tex): Theorem main (Breaker wins G_{beta0} => q* <= (sqrt beta + o(1)) sqrt n for beta > beta0); Prop sim, Prop real; Cor fixed (F* of any sign); Cor static-cor; Prop four (beta > 4).
* PROVED (part of Prop real): blocked pairs can be left out of S, with a weight that falls from 1 to 0 between gain chi and 2chi. NOT examined: a sharp threshold 1[G <= chi].
* OPEN: any win of G_beta, or (M)_beta, for beta near 2. No new bound for q*. Common game for G and the game Q of fullinfo.
* NUMERICAL (weak, check_debts.py, check_debts.txt): debts and jars stay far below the proved bounds under random, greedy and shrinking-support demands. The "greedy" run is trivial (each demand is paid at once). The proved bound for the debts (600 to 1900) says nothing at these n; it is small only for very large n. So these runs do not test the asymptotic statement.
* NUMERICAL (a throw-away simulation of Section 4 at n = 400, not kept): the error of ln F' from late labels was 0.53 and 0.54 on counted pairs (bound of part 4(a) for these parameters: 4.1), 0.93 to 1.01 on all pairs. With debts the total error was 1.3 to 1.4, with debts up to 0.5. This is far above the kappa/8 that the proof needs. n = 400 is far too small for the constants; the run supports the bound 4(a), it does NOT show that F' is close to F.

## Second reader (REFEREE.md)
Another AI agent re-derived the chain of Theorem main and found no gap. Corrected after the check: the text had said that (M)_beta near 2 is open and that sqrt 2 is reduced to it. That was FALSE: by ../memoryless/NOTES.md, (M)_beta fails for beta < 1 + sqrt(17)/4 = 2.0307. The line "OPEN ... or (M)_beta, for beta near 2" in Save 6 is void. Theorem main is not affected.
Small repairs of wording named in REFEREE.md: features divided by Lambda' = 3 Lambda (done in the text); in Lemma noexc (own) the number sigma has to be capped at 1; "gain now" in the duties means the window of the current turn; the model R of fullinfo lies in G after an arbitrarily small increase of beta.
