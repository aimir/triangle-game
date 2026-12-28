# link3: from an n-free continuous model to the real triangle game

Files: `link3.tex` / `link3.pdf` (all proofs), `check_model.py`, `check_rows.cpp`, `check_twocells.py` with outputs `.txt`.
References: [T] = transfer2/transfer.tex, [L2] = link2/link2.tex, P = model of smallcase/smallactive.tex Section 1.

## 1. Result in one paragraph
Model L ("P with late information", link3.tex Section 1) is a game on finitely many cells with masses. n does not occur in it.
(H)_beta: for every level bound Lambda there are tau, delta, chi, B, D such that Breaker keeps S <= 1 on all playable pairs of L, for EVERY finite set of cells and all masses.
**PROVED (Theorem 1): (H)_beta implies q*(n) <= (sqrt(beta)+o(1)) sqrt n.** So (H)_beta for all beta > 2 would give q*(n) = (sqrt 2+o(1)) sqrt n.
"PROVED" means: complete proof in link3.tex, read twice by its author (an AI agent). A second AI agent then went through every step of Sections 2-5 (strategy, all lemmas, both propositions) and found no gap; it also wrote its own test of the strategy on a real board, not based on the programs here (`full_strategy.cpp`, `.txt`: errors stay below the limits of the proof at n = 1500, beta 4.4, one label; without step 5 the row error exceeds the limit; the lemmas on marked pairs are not touched by this test). No human has checked it.
There is NO new unconditional bound. (H)_beta is known only for beta > 4. It is OPEN whether (H)_beta is true for 2 < beta <= 4.

## 2. Where L differs from P
Harder for Breaker:
1. A row claim at cell x hits all cells with a label in a set R. There are B labels; a cell changes its label at most D times; Maker delays each change by up to delta of edge mass. At most B row claims per step, total claims at x at most B m_x. (Breaker chooses the labels at the start.)
2. Price s/(m_x(w_x(R)+tau)) instead of s/(m_x w_x(R)); pairs stay playable until F < tau e^{-Lambda}.
3. S counts F_kj also if all pairs between k and j have been closed by threats (rho = 0). The open mass w is as in P (with rho).
4. Steps have positive size.
Easier for Breaker:
5. No plays inside a cell (Maker can use two cells instead).
6. Blocked pairs: two cells that both gained more than chi in the current and the previous window (length delta) are closed, Lambda delta <= chi^2.
No margin eta is needed; it comes from beta' > beta.

## 3. Statements
| statement | status | assumptions |
|---|---|---|
| Theorem 1 (transfer) | PROVED | (H)_beta; n large in terms of all constants |
| Lemma block (a blocked pair is closed on the board) | PROVED | Lambda >= 25/(kappa beta), Lambda delta <= chi^2 |
| Lemma turn (budget, row claims valid) | PROVED | strategy not stopped |
| Lemma wt, three (random claims, at most 2 tau n marked pairs per vertex) | PROVED | row bound holds at each random claim |
| Lemma rows (fewer than K sqrt n ln n heavy vertices) | PROVED | survival numbers depend on Maker's edges only |
| Lemma few (fewer than K ln^2 n exceptional partners per vertex) | PROVED | same, and labels change at most D times |
| Lemmas low, noexc, rowb (no stop by S1, S2, S3) | PROVED | the lemmas above |
| Prop four: (H)_beta for beta > 4 | PROVED | one label is enough; gives back 2 sqrt n |
| Prop noblock: first version L_0 is won by Maker for beta <= 2.15 | PROVED | L_0 = no blocked pairs, all labels 1 at the start |
| one-label rule keeps S <= 1 at beta = 4.4 | NUMERICAL | 4 simple Makers, 6 and 12 cells; largest S seen 0.42, so these Makers are weak and this tests the code of the model more than the statement |
| step 5 is needed and works | NUMERICAL | one attack type, n = 3000 and 6000, beta = 4.4, one-label rule |
| two-cell plan against L_0 | NUMERICAL | only constant shares of Breaker on a grid; agrees with Prop noblock |
| (H)_beta for 2 < beta <= 4 | OPEN | no rule and no refutation |
| "a winning rule for P gives one for L" | OPEN, HEURISTIC hope only | nothing proved in this direction |

Remark 1 after the proof of Theorem 1: only equal masses, equal steps and schedules that come from real edge sequences are used, so a rule for a restricted class of Makers gives the bound for that class. PROVED (same proof).

## 4. The four difficulties of the task
(a) Fast set unknown: moved into the hypothesis (late labels). Not solved, but now free of n.
(b) Slow-slow plays, large leaves: the transfer proof treats all vertices alike. The difficulty stays inside L.
(c) Exceptional pairs: solved. O(n ln^2 n) pairs in the whole game, a queue closes each in O(sqrt n ln^2 n) turns, and in this time a booked claim changes F by O(1/n) relative, so nothing grows. Needy vertices of rule M do not occur here.
(d) Real threats against the value of P: solved in favour of P. Maker need NOT be given the choice. Averaging over the class is enough for all but O(sqrt n ln n) vertices; for these the budget that is free because threats were not real pays for the damage (potential, step 5).

## 5. Failed ideas
* First version of the hypothesis (L_0): false for beta <= 2.15. Two tiny cells are played against each other to level 1/5, then a star at the one with fewer claims. Labels come too late to aim at the pair. Repair: blocked pairs, and Breaker chooses the first labels.
* S with the factor 1[rho > 0]: then a vertex can have O(sqrt n ln n) exceptional partners, more than q can close at once.
* Closing all pairs at heavy vertices by a queue: too slow by a factor ln n; Maker can waste about n threats at one vertex in n turns.
* Letting Maker choose how many threats are real: the real cost is 1 but only F is credited. Not needed.
* An unreal threat hurts two rows but frees one claim. Solved by ignoring pairs between heavy vertices (cost |X| = o(n)).
* Changing all labels at the end of a block: the concentration argument fails. One label per n^{3/8} turns instead; hence the delay in L.
* Price without tau, or unbounded total of claims at a cell: comparison or union bound fails.
* Price that ignores forced claims (no rho in w): seems too expensive for Breaker (HEURISTIC).
* Unconditional bound if all Maker edges touch an unknown set of alpha n vertices with absolute alpha: not obtained.

## 6. Where a referee should look first
1. Lemma rowb part (A): the level-set inequality, the case v in X with the counter r_v, and that step 5 pays although each threat lies in two rows.
2. Lemma rows and Lemma few: union bounds over Maker's edge sequences. They need that the rule of L never looks at the board.
3. Order of dependence: row bound -> random claims valid -> lemmas -> row bound. Each stopping reason is treated only up to the first stop.
4. Strength of (H)_beta: late labels, tau and S without the indicator could still make it false for some beta > 2 (as happened to L_0). Plans that repeat small plays of tiny pairs over many windows have not been examined.
5. Everything is asymptotic; the number of cells is unbounded.

## 7. Commands
    pdflatex link3.tex        (twice)
    python3 check_model.py > check_model.txt        (about 8 s)
    python3 check_twocells.py > check_twocells.txt  (about 2 s)
    g++ -O3 -march=native -o check_rows check_rows.cpp
    ./check_rows n beta victims comp seed    for (3000 4.4 1), (6000 4.4 1), (6000 4.4 6), each with comp 0 and 1, seed 1 > check_rows.txt
check_rows, largest D_x/n at the end: without step 5 0.21 to 0.23, with step 5 below 0.001.
