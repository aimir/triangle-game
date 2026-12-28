# labels: rules for the model of ../link3 with few labels

Aim: prove (H)_beta of `../link3/link3.tex` for beta as small as possible. By Theorem 1 there, (H)_beta gives q*(n) <= (sqrt(beta)+o(1)) sqrt n in the real game.

## Start: one label (derivation HEURISTIC until written out, numbers NUMERICAL)
One label: F_ij = a_i a_j. Load M_i = sum of m_j h a_j over the plays at i (a_j before the play). Then S_ij <= a_j M_i + a_i M_j, and the open mass w_i <= a_i.
Keep M_i <= phi(a_i), phi decreasing, phi(1)=0. Put r = -da/dphi. It is enough that i gets s_i = m_i m_j h a_j r(a_i) and j gets s_j = m_i m_j h a_i r(a_j). The budget beta (1-S) m_i m_j h suffices if
    a_j r(a_i) + a_i r(a_j) + beta (a_j phi(a_i) + a_i phi(a_j)) <= beta   for all a_i, a_j in [0,1].
With G(a) = r + beta phi this is  a_2 G(a_1) + a_1 G(a_2) <= beta  (linear in G), and phi solves  -da/dphi = G(a) - beta phi  from a=1. Needed: a reaches 0 (then phi stays bounded and S <= 1 by the inequality).
G = beta (1-a/2) is allowed; it is Prop. "four" of link3 with better bookkeeping and works for beta > 3.187 (closed form: 4 ln(4/(4-beta)) >= 2 beta).
`one.py` optimises over G (convex problem): works down to beta about 3.04 (sqrt = 1.744), fails below about 3.026.

## 2026-12-28, plan for B labels (status of everything here: PLAN)
Notation: beta_B = infimum of the beta for which some rule with B labels wins L.
1. Write out the one-label theorem with tau, delta, B (labels.tex); closed-form bound; optimal G; lower bound for ALL one-label rules.
2. Look at the limit B -> infinity from Maker's side. Observations to be checked first:
   (i) the number of windows is at most Lambda/delta, so labels can record the coarse history window by window (label at window r+1 = function of labels at window r); the circularity goes away, B is a tower but finite.
   (ii) L charges S also for pairs that are already closed by threats (rho=0, point (3) of link3 Section 1). Maker can play in tiny clusters, so that the common neighbours fall on few pairs: then rho=1 for almost all pairs all the time, and the forced claims never lower the open mass. Limit game "P without credit" (P0): budget beta(1-S), price = mass times F, no rho at all.
   Question: is the threshold of P0 above 2? If yes, L is stuck, and the reason is S without the factor 1[rho>0].
3. Rules for P0 with finite certificates.

## Observation 1 (WITHDRAWN the same day): "P without credit is lost at beta = 2 by one play inside a set X and a star from X"
The second-order calculation forgot that claims inside X x X also slow down S on X itself (slope F_XX < 1 when the star is played on X).
If Breaker leaves X open to the star until the end he gains a FIRST-order amount x D (1-D), D = 1 - F_XX. Numerically (xx.py, best simple answer) S stays at .67 to .94 at beta = 2.
What remains true: in P0 the forced claims give nothing. Second-order bookkeeping near the star (HEURISTIC): only sets that are completely closed inside have no first-order slack for Breaker,
and there the loss of credit is 2 l^2 times the average F at the moment a cherry is formed, which is at most 1/3 (in every triple of types at most one of the three cherries is formed while its pair is open), against a gain l^2. So Breaker survives there too.

## P0, first test (NUMERICAL): the menu test of ../attack with the credit switched off (rho = 1 everywhere)
beta 2.02, one large play in 4 steps, any of 9 star attacks after each step (star steps 1/14): in all 15 + 25 + 12 cells tried Breaker has one placement with S <= .9009 (plain star: .9005). No Maker win above 2 by such plans, with or without credit.

## One label: the threshold is exact (proof plan; to be written in labels.tex)
Criterion (C) for beta: there is phi on [0,1], phi(1)=0, decreasing, with r = -1/phi' > 0 and  a[r(b)+beta phi(b)] + b[r(a)+beta phi(a)] <= beta  for all a,b.
Upper part: (C) at beta0 gives (H)_beta for every beta > beta0 with one label (tau, delta cost nothing in the limit).
Lower part: if Breaker survives with one label, take a maximal set of pairs (a, load) that Maker can have in abundance; its boundary is such a phi. So beta_1 = inf{beta: (C)} (about 3.03 numerically).
## Mass-blind certificates ("load <= function of the state", budget inequality for each pair of states): HEURISTIC: more labels hardly help
If the claims at a cell are booked at the price of a fresh environment (cost of lowering p_i = fall of F towards fresh cells), then two stars raised on fresh cells have S >= a_j M_i + a_i M_j for every choice of labels, and the binding inequalities (star against fresh cell, two nearly fresh cells) are the ones of one label.
A better rule must use that small classes are cheap (w_x(R) small), that is, the masses of the classes.

## Results so far (labels.tex)
* PROVED (written by one agent, not refereed): Theorem 1: (C) at beta0 gives (H)_beta for all beta > beta0 with one label. Corollary: one label works for beta > 3.1873 (root of 4 ln(4/(4-beta)) = 2 beta), sqrt = 1.7853.
* PROVED (same status): Theorem 5: for beta < beta_1* = inf{beta: (C)} and large Lambda Maker beats every rule with one label. So the one-label threshold is exactly beta_1*.
* NUMERICAL: beta_1* is about 3.03 (one.py).

## Near-star analysis of P0 at beta = 2 (HEURISTIC unless marked)
* If the claims of a play go to the pair itself (pair rule) and a small set V is played until it is closed inside, then for a cell u: closed mass C_u, level l_u: C_u >= 2 l_u - l_u^2 is what a star from u needs. Loss at u: each triple {u,j,k} costs at most 1/2 m_j m_k (only if the SECOND of the three pairs contains u), credit is 1/2 m_j m_k. So second order is always fine, but with EQUALITY for every u for which each pair j,k was played before or after both uj, uk.
  Example: fresh y, star on V and then on the rest. There the balance is zero to second AND third order; it is decided at fourth order. In P (with credit) the margin is mu^2/4. So without the credit the game is critical in many more positions.
* NUMERICAL (pr.cpp): for the pair rule this tie can be broken in favour of Maker: three sets of total mass .6 played pair by pair in the order 12 01 11 02 22 00, then a star of a fresh cell: balance -7.4e-4 < 0 at beta = 2. So the PURE pair rule loses P0 at beta slightly above 2. (With one set: +1.6e-3.)
* Repair (third order): cells of V have second-order slack on average (1/3 of the credit), and claims of size c on V x Phi gain about 1.5 mu c for every fresh star. So Breaker can turn all ties into a third-order gain. No perturbative Maker win at beta = 2 is left by this count.
* PROVED with exact rational arithmetic (`one_exact.py`, output `one_exact.txt`): (C) holds at 3.085 and is impossible at 2.97. So 2.97 < beta_1 <= 3.085 for one label (sqrt between 1.723 and 1.757). NUMERICAL: beta_1 is about 3.026 (grid 80; LP values at grid 100 extrapolate to the same range).
* NUMERICAL: random search over trees (search.py of ../attack, best answer of Breaker by mixed integer programming) in P0, beta 2.02, 3 large + 2 tiny types, 700 s: largest value .756 (with credit the same kind of run gave .749). Weak evidence.

## B > 1: trials with explicit rules in P0 (NUMERICAL; simulator without delay, tau, credit)
Control: for one label (exact threshold about 3.026) the search (8 types, 15 to 25 s) finds a Maker win at beta 2.9 (S 1.058 at 32 times finer steps) but NONE at 2.97 (.93) and 3.0 (.90), where wins are known to exist. So the control is only moderate: this search can miss wins within about 0.1 of the threshold, and "no win found" must be read with that error.
Lost in seconds, also with one label per type (B = infinity): equal halves for both ends (at 2.5); "needs first" R_w <= g(L_w) with needs served in proportion (2.1), or larger load first (2.1).
Reason for the last two: without credit the needs of both ends cannot be met. Labels alone do not help: the split between the two ends is the problem.

## New plan (status: PLAN): finitely many labels, vertex criterion without credit
State of a cell: load M_i, bound y_i=N(M_i) for all p_i(j), bound w_i <= W(M_i)-kappa+small. Hedges (all labels at once) lower y; the REST of the budget goes to the pair of classes (row i on class(j) or row j on class(i)) and lowers w at both ends.
Criterion (V_b): with q=pW, p=-N'/N, E=-W', W(0)=1, W(X)=0:   y'q+yq'+b(y'M+yM') <= b   and   y'E+yq'+b(y'M+yM') <= b   for all M,M' in [0,X].
(It is the criterion of paper/theorem2 with the credit |N(v) cap U_u| removed. One label is the case W=N, E=q.)
Labels: coarse (M, w). Excess e=w-(W(M)-kappa). Row claims hit a whole class, so only the row end is served exactly. Repair:
 (1) potential sum m e^{lambda e}: the end with the higher excess gets the row, the class of the other end gets the average; so the mass of cells with e >= kappa/4 is tiny;
 (2) if the class of the partner has tiny open mass (tiny class, or class spoiled by the delay): the cell that entered its label EARLIER gets the row exactly, the later one gets a small share, which closes it to all earlier ones after a small load. So this costs every cell only a small total load.
If this works: (V_b) at b0 gives (H)_beta for beta>b0 with B finite, so lim beta_B <= inf of (V). Next: compute inf (V); write the proof.
* NUMERICAL (crit.py): inf (V) is about 2.89 (7 knots for p; the same program with credit gives 2.150, the known optimum there is 2.136, so expect 2.87 to 2.89). So the plan would show that several labels beat one label (2.97), but not that the limit is near 2.
* HEURISTIC: why (V) is so far from 2: a fresh cell i played against a cell j of high load M' gets only budget 1-M'; with credit the forced claims at i make up for it. In P0 this deficit is real: E_u - A_u is of first order when u plays a tiny set J of load l. If all closings are 0/1 the balance is again an exact TIE (J open mass (1-l)^2 lasts for a time share 1-l at the end of the star of u); if the closings of J are spread evenly Breaker gains l(1-l) times the mass of J. So hedging is needed in P0 already at first order, unlike in P.
* NUMERICAL: local search around the critical star in P0 (local.py of ../attack, beta 2.02, steps .02 and .1, 500 s, 8 starts): best .8999, plain star .9005. No win. This search has no positive control, so the evidence is weak.

## Proof plan for "criterion (V) gives (H) with finitely many labels" (checked in outline, to be written in labels.tex)
Order of constants: eps (label grid for (w,M), so B ~ eps^-2, D ~ 1/eps), lambda = c/eps, chi = eps^3, tau = eps^16, delta last. Excess e_i = w_i - W(M_i) + kappa, W(0)=1+kappa.
* Every step: hedges (y_j q_i + eta1) mu at i on ALL labels, same at j; the rest g >= (what either end still needs) + eta mu/2.
* "Row i on class(j)" is GOOD if class(j) has open mass >= sqrt(tau) for i and few of its cells have excess below e_j - C eps. Then sum m e^{lambda e} does not grow.
* If j is slow (gain <= chi in two windows) a failure means: class(j) is thin for i (cells whose label is out of date have mass O(delta/eps)).
* No good option: both slow -> the cell that entered its label earlier gets g on ALL labels (exact), the later one is "forgiven" and spends eta1 mu on the thin class: total load forgiven <= (D+1) B theta1. One fast (blocked pairs: not both): slow one recent -> it is forgiven (<= 2 chi per label period), else the fast one is forgiven (<= theta1 per window and label, at most 2 Lambda/chi windows).
* Cells with excess >= kappa/8 have mass <= e^{-lambda kappa/8} << sqrt(tau), so their class is always thin, so such a cell is never left unserved except when forgiven. Hence excess <= kappa/4 for all cells.
* PROVED in exact integer arithmetic (`vert_exact.py vert_table.txt 2.92`, output `vert_exact.txt`): (V) holds at 2.92. NUMERICAL: inf (V) is about 2.888 (grid 121, 14 knots). As 2.92 < 2.97 <= beta_1, the theorem will show that finitely many labels are strictly better than one.
* CORRECTION: the paragraph "Mass-blind certificates ... more labels hardly help" above is too pessimistic. It overlooked that the free claims can close the pair of classes and lower the open mass w at BOTH ends, so hedges get cheaper (price w instead of y).
* PROVED (labels.tex, Theorem 7 and Corollary 8, written by one agent, not refereed): (V_b0) gives (H)_beta for all beta > b0 with finitely many labels (number independent of the cells, but growing with Lambda). With the certificate: (H)_beta for all beta > 2.92, sqrt = 1.709.

## Simple rules in P0 with one label per type (NUMERICAL; simulator lab.h / labsrch.cpp; 7 types, 14 s search each, value at 32 times finer steps)
Rule: share pi of the claims on the played pair, the rest at the two ends in the ratio (.1+load) or 1:1, lowering the largest F first.
| beta | pi | ends | largest S found |
|---|---|---|---|
| 2.7 | 1 | - | .77 |
| 2.4 | 1 | - | .98 |
| 2.2 | 1 | - | 1.087 (Maker wins) |
| 2.7 / 2.4 / 2.2 / 2.1 | .7 | .1+load | .58 / .73 / .90 / 1.128 (Maker wins) |
| 2.2 | .85 | .1+load | .92 |
So P0 seems to be a Breaker win at least down to about 2.2 with a very simple rule. Control: moderate (with one label the same search misses wins within about 0.1 of the threshold).
  At beta 2.1 all variants tried lose (pi .6 to .85, ends (0 to .4)+load): smallest S found by Maker 1.02 (pi .7, .4+load). With pi .4 and equal ends, the rule M(.4) that no search beat in P (with credit) at 2.02, Maker already wins P0 at 2.5. So the missing credit does hurt simple rules; whether it hurts the best rule is OPEN.
* Files: vert_search.py (finds the table), vert_exact.py, vert_table.txt (certificate), lab.h, rtab.h, labsrch.cpp (search against rules in P0), pairrule.cpp (pure pair rule near the star).

## Summary 2026-12-28 (labels.tex / labels.pdf, 10 pages)
| statement | status |
|---|---|
| one label works exactly for beta > beta_1* (for large Lambda), 2.97 <= beta_1* <= 3.085 | PROVED (one author, exact computer check of the two numbers) |
| beta_1* about 3.026 | NUMERICAL |
| finitely many labels (number depends on Lambda): (H)_beta for all beta > 2.92 | PROVED (one author, exact computer check of a table) |
| best value of the vertex criterion about 2.888 | NUMERICAL |
| beta_inf = inf{beta: (H)_beta} = threshold of P0 (model P without credit for threats) | HEURISTIC |
| beta_inf at most about 2.2 | NUMERICAL, weak (one simple rule, moderate control) |
| beta_inf = 2, or > 2 because of the missing credit | OPEN |
| values beta_B for a fixed number B >= 2 of labels, same number for all Lambda | OPEN, no numbers obtained |
Weaker hypothesis worth proving in link3: count F_kj in S only where rho_kj > 0 (or lower it by rho). This gives the credit back; the transfer proof would then need that threats at different neighbours are nearly independent also inside clusters.

## Check by a second AI agent
Theorem 1 (criterion C gives a one-label rule), the closed form 3.187, and Theorem 7 (condition V gives finitely many labels) re-derived step by step: no gap. The points named as weakest were checked first: in case (c2) with a fast end, the partners counted in window r have had their label since before window r-1, so remark (R) applies; the potential in (D) pays for the partner because the class contains the partner's equals up to C_1 eps. Theorem 5 (one label loses below the threshold) was read completely, with the averages and the order of constants checked, no gap found.
Certificates rerun: 2.92, 3.085 and 2.97 pass, the negative controls (2.91 for the table, 3.05 for the lower bound) fail as they should. `vert_indep.py`, written from the statement of (V), agrees for 2.92 (least slack .001).
No person has checked any of this.
