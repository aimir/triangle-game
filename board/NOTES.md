# Transfer from the group model to the board (work log for board.tex)
Written by an AI agent. Labels: PROVED (written out in board.tex, checked by its author only) / DERIVED (argued on paper) / PLAN / OPEN / FALSE.
Notation: q^2 = beta' n, beta' = (1+rho)^2 beta, Breaker has (1+rho) q claims. (H_beta): in the group model the pair rule keeps S <= 1-eta for all finite plans, all masses, at all pairs that are open.

## After the two referee reports (boardcheck1/, boardcheck2/)
Repaired in board.tex: (m3) at the index l=1 (the line on which the clock of k is 0 may carry mass in the limit: the term is replaced by 0); fact (iv) now covers step functions of the clocks; step (6) stops at the first vertex that does not fit; one place for the choice of the slow sequences; averages over l != k in Proposition comp; the set Y* depends on n; why errors do not add up over the steps.

## Route chosen (version 3)
Black box use of (H_beta). The board is compared with a finite plan by a COMPARISON PRINCIPLE, not by Gronwall:
if (D,H) closes at least as much as the pair rule does for the same D, then H <= H* and S <= S*, where H* is the pair rule. So only one-sided inequalities are needed and errors do not multiply.
Differences to DESIGN.md: DESIGN.md runs the proof of s1.tex on the board (lists L1-L6). That is not needed here; its reason (no Gronwall constant that grows with the number of cells) is met by the comparison principle.
Advantage: the transfer does not depend on the inner form of s1.tex or of its certificate, only on the statement (H_beta). I have NOT checked L1-L6 of DESIGN.md.
Taken over from DESIGN.md after re-deriving: rule (a) (claim pairs of two rows that are both fast in the window), and "all but eps n rows is enough, the others are killed inside one window".
Taken over from calibcheck/REPORT.md after re-deriving: calibration with moving tests (here with |F| <= 1 and constants 23, c <= 1/23), claims at pairs where |N(k) & O(y)| jumps, monotonicity.
Attack B1 (hidden set A) is met by the tests 1[z in O_s(y)] for single rows x and ALL y (Lemma "last windows", (J2)).

## State of board.tex (all steps 1-13 are written out; checked by the author only)
| step | place in board.tex | label |
|---|---|---|
| calibration with moving tests and classes of turns | Theorem 2 | PROVED (inequality also tested on 300 random small games, scratch program, not kept) |
| degrees, edges between sets | Lemma "sets" | PROVED |
| loads: every row is served when its load reaches n^(1/10); loads stay <= 2 n^(1/10) | Lemma "Loads" | PROVED |
| fast row meets few fast partners | Lemma "Fast partners" | PROVED |
| N_t(k) looks like the free claims on O_t'(x) & Y, for EVERY x, all but few k | Lemma "Neighbourhoods" | PROVED |
| free claims, own and passive threats on all large sets | Lemma on the three balances | PROVED |
| few flagged rows, killed in one window | Lemma on flags | PROVED |
| last two windows of a single row | Lemma "last" | PROVED |
| limit object, equation of the bulk | Sections 7 | PROVED |
| equation of one marked row (conditional expectation on cylinder functions) | Section 8 | PROVED |
| comparison with finite plans | Section 9 | PROVED |
| end | Section 10 | PROVED, given (H_beta) |

## Points that decided the form of the proof
* FALSE: single row tests with frozen partners alone. Maker plays k just before xk. Cure: rule (3), pairs of two fast rows are claimed.
* FALSE: single row tests that follow |N(k)&O(x)| exactly. Movement 1/q per closing at x, together n/q, gives an error of order n. Cure: loads. Row x is updated only when served; at the service all k with |N(k)&P(x)| >= (ln n)^5 are claimed, so an update moves the test by (ln n)^5/q, and there are at most n^(9/10) updates.
* A plain first-in-first-out queue for the services fails (Maker makes all rows due at once). Largest load first works, because a service of load p costs only 2p/(ln n)^3 claims.
* Atoms: a partner k may jump at the very moment of the claims xk. The state of k must be read on the clock of k, not at a global time.
* Not used: L1-L6 of DESIGN.md, Theorem B and Section 4 of calibcheck/REPORT.md, regularity for sparse graphs.

## Taken over without checking
(H_beta) itself (pairrule/s1.tex, computer-assisted). Cited standard facts: weak regularity (Frieze-Kannan), martingale convergence, Hoeffding, Bernstein.
