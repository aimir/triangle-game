# Referee notes on link3/link3.tex

Status words: PROVED / NUMERICAL / HEURISTIC / OPEN.

## Plan
1. Part 1: read link3.tex line by line; re-derive Lemmas 2 (blocked), 3 (turn), 4 (weights), 5 (three bounds), 6 (few heavy rows), 7 (few exceptional), 8 (S1), 9 (S2), 10 (S3), and the translation (V as cells, prices, budgets).
   Checklist: order of constants, moments of a turn, first turn of heavy vertices, label changes, union bounds, dependence, missing claims, legality of Maker's step.
2. Part 2: hypothesis (H)_beta: try to construct a Maker win in L for some beta > 2.
3. If (H) fails near 2: smallest repair of L and whether Theorem 1 survives.

## Findings, Part 1
First complete pass over Sections 1-4 done by hand, every inequality re-derived:
- translation (transl), (budget), price factor, windows, order queue: correct. [PROVED = re-derived]
- Lemma 2 (blocked): correct (count: >= (chi q/2 -1) kappa q distinct y, <= 12 delta n/chi of them; needs Lambda >= 25/(kappa beta)).
- Lemma 3 (turn): claim count 1+6eps+5kappa < 1+7kappa ok; (valid) ok, uses 3 eps_0 B = 3 tau/4.
- Lemma 4, 5 (weights, a, b, c): correct, exponents checked.
- Lemma 6 (rows): union bound over Maker edge sequences ok, needs only K_X eps_0^2 > 4 C_0 sqrt(beta).
- Lemma 7 (few): disjointness, rounding, entropy O((q+k) ln^2 n) ok.
- Lemma 8 (S1), 9 (S2), 10 (S3): correct on first pass; level-set argument, both cases v in X / not in X ok.
- Prop four (beta>4): correct.
No serious gap so far. Order of constants ok: kappa -> C_0,Lambda -> tau,delta,chi,B,D -> eps_0, omega, K, K_X -> n.

## Findings, Part 2
(in progress)
IDEA A [HEURISTIC, being worked out]: in L the forced claims can be made worthless. S counts F_kj also when rho_kj = 0 (difference (3) to P).
Maker takes M -> infinity equal cells and plays only along a sparse graph on the cells (bounded cell degree about x/delta, no triangles). Then rho = 0 only
on o(1) of the pairs, so w_x(R) = sum m F without any credit for forced claims, and every pair of the sparse graph stays playable. So L is at least as hard as
the game N_beta = "P with rho = 1 everywhere". First-order count at beta = 2: centre a at level y, closed to (1-y)^2, played against a fresh u:
budget 2(1-y); need of a 2(1-y), need of u 2(1-y)^2. In P the need of u is paid by the 2y forced claims u-N(a). In N nobody pays it.

### P0 (= P without credit for forced claims): first-order analysis at beta=2 [HEURISTIC, hand]
(labels/NOTES.md, written in parallel by someone else, asks the same question "is the threshold of P0 above 2?".)
Small plays: densities y*d, closings y*g, y -> 0. A tiny star from u survives iff G_u - 2 l_u + 2J(d,g) >= 0, where G_u = sum m g_u., l_u = level of u and
J = min_Maker max_Breaker int_0^1 [ sum_w x_w(t) g_{w k(t)} - sum_w m_w d_{k(t)w} Phi_t(w) ] dt, sum m Phi_t = (1-t)^2.
Budget: average of G_u - 2 l_u is 0. With g_ij = l_i + l_j and Phi uniform J >= (2/3) sum lambda_k l_k > 0. So small plays alone do not beat P0; the
missing credit costs first order (the second term), but uniform closings gain more (first term). A Maker win in P0 must use plays of finite size.
Next: numerical search in P0 against good rules, then against every Breaker answer (MILP on a fixed tree).

### Plan Z (play inside a small set Z to level y, then a tiny star from outside: Z first, then F): FAILS [checked by hand, first order]
I first believed that it wins P0 at beta=2. Error found: Breaker keeps Z open for u and closes F first; at the end Maker has to play Z for a level sqrt(s) >> s,
and there S_uZ grows slower because F_ZZ < 1. This gives Breaker about +y, against Maker's gain of about y s/4.
### General first-order statement for P0 at beta=2 [PROVED for the linearised game]
Setting: trunk densities y*d_kw, y -> 0, d fixed, symmetric; Breaker answers on the pair just played, so F_kw = 1 - 2 y d_kw + O(y^2). Then a tiny star from any type u
(fresh or already of level y L_u, L_u = sum_w m_w d_uw), again answered on the pair just played. t = level gained by the star, k(t) = type played at time t, x_w(t) = part of it on w.
Maker completes w only by playing it until it is closed, so the open mass at w is b_w(t) = int_t^1 2(1-t') dx_w(t') + O(y), and
  S_{u,k(t)} = t + y [ L_u - 2 sum_w d_{k w} x_w(t) + sum_w d_{k w} b_w(t) ] + O(y^2).
Breaker needs int 2(1-S)dt >= open mass at u at the start = 1 - 2 y L_u. The L_u terms cancel; what remains is 2 y J with
  J = int int_{t'<t} 2 d(k(t),k(t')) dt' dt - int int_{t'>t} 2(1-t') d(k(t),k(t')) dt' dt = int int_{[0,1]^2} max(t,t') d(k(t),k(t')) dt dt'  >= 0,
with equality only if d = 0 (symmetrise both integrals: they are int int d and int int (1-max) d).
So for a fixed d and small y the lost credit is always smaller than the gain by the closed pairs. No win by plays of small level near beta = 2.
Limits: not uniform in d (J is of order s^3 for d = 1 on one set of mass s that is met first), and nothing is said for trunks of finite level.
### Small special mass alpha, any levels, P0 at beta=2 [HEURISTIC, first order in alpha]
Sets A_i of mass alpha a_i with level y_i on the bulk N: pairs A_i x A_j cost O(alpha^2), closed for nothing. g_i=(1-y_i)^2. Tiny star u in N: keep A_i open, close N.
Slack = alpha sum a_i (1 - 4 y_i (1-y_i)^2) >= .4 alpha sum a_i > 0 (both loads y g: own level and lost credit). S_{u A_i} <= g_i + ... < 1 at the end. So no win.

### P0 against every Breaker answer on fixed trees [NUMERICAL]
attack/menu.py with rho = 1 (no credit), beta 2.02, trunk XY, 24 cells (x,y in .03 .08 .15 .25 .4), star launches after every step: placement with S <= .9001 in all 24
(star value .9005), 1-11 s each. So this family of trees does not beat P0 either. XR and XX: 5 cells, same result.

### Part 1, second pass over the delicate points (order of events in a turn, label changes, first turns of a heavy vertex, missing claims, queue) [re-derived]
No gap found. See the list in the report.

### Weakness of the earlier menu test (concerns attack/menu.py, also my 29 cells above and the 52 cells in labels/NOTES.md)
The star launches of menu.py end on ONE large type (mass .5 to .9) after at most one short first leg. A star that only has to be stopped on mass r is critical at beta = 2r, not 2,
so at beta 2.02 these launches are far from critical and "S <= .9" says little. [checked: with the same menu the smallest beta that Breaker survives is below 1.6 in 11 of 14 cells]
A proper test needs stars that go through ALL types in an order that depends on Breaker's claims. Done below by dynamic programming (two types).

### Exact star test in P0 with two types (dp2.h, trunk.h, single.cpp; will be copied here) [NUMERICAL]
For a macro state (F,d) of two types Z, F the table W(x_Z,x_F,phi_Z) = largest open share phi_F with which a tiny star is still stopped is computed backwards;
Maker chooses the leaf type after every step, Breaker the split of his claims. "Slack" = W - phi_F in mass units, at beta = 2; the empty board gives 0 exactly (checked: 1.0000 at three grids, .9688 vs .9687 at beta 1.95).
Hand check of the program: Z of mass s played inside until it is closed (all claims inside): level s/2+s^2/12, slack of a star from Z = +s^2/12 (in P with credit: +s^2/4), program .0009 at s=.1 (.00083). This is NOT a proof that P0 is safe there; it is one position.
So the lost credit costs 2/3 of this margin but does not make it negative.
Also: closing Z x Z costs s^2/2 and gives every fresh star a slack of about s (Z is left open to the last and is then harmless). So criticality at beta=2 is a feature of the EMPTY board only.


Error in the first version of dp2.h, found by a control run with a handicapped Breaker (slacks of -1.2 that vanished in the hand check): when the assumed phi_F was too large the state was
called lost although a smaller phi_F survives. This was wrong only to the disadvantage of Breaker, so the positive slacks stay valid; corrected by bisection.
Second trap: the phi-grid must be much finer than the leaf step (np >= 16 n). With np = 4 n, ZZ with s = .35, level .02 shows slack -.0004; with np = 16 n and finer it is +.006 to +.008. No Maker win.
[SUPERSEDED by the runs with a fresh star below] Results at beta = 2 (single.cpp, one macro play ZZ, ZF or FF, s = .1 .2 .35 .5 .7, level .02 to .35, star from Z or F after half and after all of the play): slack positive in 72 of 75 cells;
the other three (ZZ; s=.35 level .02; s=.5 level .02 and .05) showed -.0004 to -.0006 and were rechecked with np = 16 n: +.006, between +.0007 and +.0043, +.021. So positive in all 75.
multi.cpp (hill climbing for Maker over s and 2 to 4 macro plays, old dp2.h, np = 16 n, 4 restarts): best values for Maker 0 to -.0010 with few Breaker tries, all +.0025 with more tries. No Maker win.
Limits: two types only, Breaker knows the whole trunk in advance, one tiny star after the trunk. This is weaker than the game.

### Correction of the star test: a star of a FRESH vertex (level 0) was missing in the runs above; it is the most dangerous one. Added; runs repeated at beta 2.02 (empty board: slack .01)
- Positive control: Breaker with all claims on the played pair ("pair rule"): ZZ .15 then ZF .45 (s = .4126), fresh star: slack -.096, -.091, -.089 at three grids, so a win for Maker. (attack/NOTES.md reports the same kind of win in P.)
- Free Breaker, single.cpp, 75 cells: smallest slack +.0109, that is, never below the empty board.
- Free Breaker, multi.cpp (2 to 4 macro plays): see multi_2.02_d.txt and the summary at the end.
- rs.py (random trees with the MILP): pair rule beaten by almost every tree, best answer gave .9275 on the one tree finished (coarse steps, bound .85, not refined). Too slow to be evidence.
- k12.py, k12b.py (star A on K1, star B on K2, A x B, star of A on K2) against the pair rule: values .47 to .68, no win: B's own star has closed B x K2, so A gains no threat on K2 through B.

### L against P0 [HEURISTIC, both directions]
L is not easier for Breaker than P0: Maker takes M equal cells and plays only along a sparse triangle-free graph on the cells; rho = 0 only on o(1) of the pairs, so forced claims lower no price, while S counts F on these pairs.
L is hardly harder than P0 (delta -> 0 after tau, chi; B a tower of windows): rows are aimed at single cells x, labels remember the window history, late information costs O(delta/chi) + O(chi).
Why the plans of the type "two tiny cells" fail in L, though they win L_0:
1. Small gains of tiny pairs over many windows: after a gain of chi/2 the cell has its own label (D may exceed the number of windows, at most Lambda/delta), from then on its pairs to other tiny cells are closed at a price of
   tiny mass, and every window with S < 1 gives a fixed amount beta(1-S)delta of claims. Gains below chi cost Breaker O(chi) in S.
2. Many tiny pairs at once: on the level of labels this is one play V x V with small density; S is the same as in P0. The labels do not run out, because B is chosen after Lambda, delta and can count all window histories.
3. Cells alike for long, then different: the history label separates them one window after the difference has reached chi; the loss is O(chi).
4. Many cells fast at the same time: fast cells have total mass at most 4 delta/chi in a window, pairs of two fast cells are blocked, the mass of all pairs ever blocked is at most 8 Lambda delta/chi^2 (small if delta << chi^2/Lambda).
These are reasons, not proofs: there is no explicit rule for L or P0 near 2, and transferring a P0 rule to L needs a continuity argument that nobody has written.
Consequence: (H)_beta for beta slightly above 2 needs that Breaker wins P0. This is more than the statement for P. Best proved rule is far away (link3: beta > 4; labels: beta > 3.187, not refereed by me).

### If P0 were lost above 2: smallest change of L [OPEN]
Count F_kj in S only where rho_kj > 0: S = sum m d F 1[rho>0]. The real number of threats has this form as soon as pairs closed by threats are really closed.
Theorem 1 does not survive this change with the present proof. Reason: a vertex may have up to O(sqrt n ln n) exceptional partners (pairs that are open although the model has them closed); with the new S they are no longer
paid for in the budget. One could close kappa q of the oldest exceptional pairs at u in each turn at u, which clears the backlog of u in O(ln n) of its turns, but the common queue of step 7 then holds up to n^1.5 ln n pairs,
that is T of order n ln n turns, and the drift term T q/(tau n) in Lemma noexc becomes of order sqrt n ln n instead of o(q). A new argument for (S2) would be needed.

### Cosmetic remarks on link3.tex
(i) Lemma rowb, part (B): the bound C_1 q for the change in a turn is used for D-tilde and D°, Lemma turn states it only for D. The same proof gives it with a larger constant.
(ii) Lemma rows: the constant 8 can be 4; harmless.
(iii) Window boundaries fall inside turns; one turn more or less is O(1) in counts and disappears in the constants.

### Not checked
No simulation of the full strategy by me (link3/full_strategy.cpp not repeated); [L2] statements used as quotations were read, not re-refereed; labels/labels.tex not refereed; no search with more than two types in the exact star test;
no plan with interleaved stars that use each other (stars of positive total mass) beyond the MILP trees.

## Summary
Part 1: no serious gap and no fixable gap found; three cosmetic remarks. Theorem 1 is conditional on (H)_beta.
Part 2: no Maker win in L for a beta > 2 found, none excluded. (H)_beta near 2 is OPEN. It needs (HEURISTIC) that Breaker wins P0, which is more than winning P.
Last search (multi.cpp with fresh star, beta 2.02, 2 types, 2 to 4 macro plays, multi_2.02_d.txt): quick values down to -.025, but with more tries for Breaker +.010 to +.027 in every restart, so no win.
The same search beats the pair rule in seconds (multil_2.02.txt: slack -.17, -.17, -.16 in three of eight restarts, -.005 in a fourth). So the control works for a weak Breaker only.

## Rerun by another AI agent (new seeds)
Usage: `multi beta n tries seed seconds maxplays`; the control needs the environment variable LOCAL=1 (`LOCAL=1 ./multil 2.02 10 12 78 60 4`). Without it multil is the same free search as multi.
* Control, claims only on the played pair, n = 10, seed 78, 60 s: beaten in one of eight restarts (slack -.171 at 36 s: s = .3107, ZF .1094, ZF .0607, ZF .1048, ZF .3165). So a single restart finds the win only now and then.
* Free Breaker, n = 10, seed 77: one restart in 210 s, quick value -.037, with more tries +.093. No win.
* The linearised statement (J >= 0) was re-derived and is correct.
