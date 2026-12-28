# From the group model to the real board: calibrated claims

Written by an AI agent. Labels: PROVED (complete in calib.tex, re-derived line by line by a second AI agent, ../calibcheck/REPORT.md, no error found; no person has checked it) / PLAN (idea with a sketch, not a proof) / OPEN.

**CORRECTIONS (after the report ../calibcheck/REPORT.md).**
* Steps 3b and 5 of the plan below are FALSE as written: tests of a single row against type cells do not see a hidden set of about q vertices, and one fast row can then have a linear number of atypical pairs, with a constant error of S, before it can be killed. No Maker win follows. A repair (tests against patterns of open pairs to a few sample vertices) is in the report, Theorem B, DERIVED.
* Step 6 is doubtful if the constant depends on the number of cells. A design that avoids the comparison of two trajectories is ../board/DESIGN.md.
* The hypothesis about the group model is now proved with computer help for every beta > 2: ../pairrule/s1.tex.
* New in calib.tex: Theorem "Functions that change with time" (found by the second agent, checked by the first).
Notation: ../pairrule/NOTES.md (group model, pair rule), beta = q^2/n. D: Maker density (load), H: open fraction, S_xk = |N(x) & O(k)| + |N(k) & O(x)| (in units of q on the board).

## In short
* PROVED (calib.tex, Theorem main). Breaker can make his free claims so that, at every time and for ALL pairs of vertex sets X, Y at once, the number of free claims between X and Y is close to the number the pair rule would have made (each play between X and Y counts q - S). The sets need not be known in advance. So late splitting of groups does no harm on large sets.
  Rule: potential with one term for every test function F; always claim the open pairs with the smallest value of G = sum of kappa*lambda_F*F. Reason: the played pair was open, so its value is at least the minimum over open pairs, and the minimum only rises.
* PROVED (Corollary rows). For every partition of the vertices into M parts, chosen after the fact, all but K q vertices x have (free claims at x in each part) = (dues of x in this part) up to eps n in total. The number q is the right order: for fewer rows it is false (take the part N(x)).
* PROVED (Corollary sets, codeg). Relative error version for small sets; exponential tail for the number of paths of length two.
* PLAN: Transfer theorem below. Together with "S <= 1 - eta(beta) for the pair rule in the group model for every beta > 2" (../pairrule/s1.tex, computer-assisted) it would give q* = (sqrt 2 + o(1)) sqrt n. NOT PROVED.

## Transfer theorem (PLAN)
Statement wanted: let beta > 2 and eta > 0 be such that in the group model the pair rule keeps S <= 1 - eta at all open pairs for every finite plan. Then q*(n) <= (sqrt beta + o(1)) sqrt n.

Breaker's strategy on the board, in every turn: (0) answer the threats; (1) most free claims: calibrated claims (Theorem main), with the family of Corollary rows, plus tests for single rows against the type cells of the current window (n^O(1) functions, same kappa = c/q); (2) a share eps3*q of the claims per turn for repairs: claim open pairs that are atypical or have S >= 1 - eta/2, at the rows just played first; claim all pairs at a "flagged" row (this kills the row).

Steps:
1. Time windows of delta*n*q turns. In a window only a small mass of vertices moves fast; the others are frozen up to a small error.
2. Type cells. Take a finite partition P that is regular for the open graph H (dense graph, Szemeredi) and for the Maker graph D (sparse, but upper regular because of Corollary sets) at all checkpoints; types carry the history (own clock, so that fast vertices are resolved).
3. Typical pairs. (x,k) is typical if for all cells Y together |N(k) & O(x) & Y| = p_k(Y) H_x(Y) and |N(x) & O(k) & Y| = p_x(Y) H_k(Y) up to eps'. 
   a) For every x at most eps2*n vertices k violate the first: D is regular and O(x) & Y is a large set.
   b) For all but K q rows x at most eps2*n vertices k violate the second: sum over k of (rank one functions 1[psi(x,k)] * 1[y in O(k)]), each of them controlled by calibration also after the fact; then regularity of H.
   So atypical open pairs are few in every good row and can be claimed when they appear (eps2 << eps3*eps'*beta). Hence every pair that Maker can play is typical, and so forced claims fall where the group model says (this gives the factor exp(-u) of the group model also for designs, cliques and other local structure of Maker's graph).
4. Rows. For every row x compare H_x(Y) with the solution of the group model for a row of mass 0 with the same plays. Sources of error: own forced claims (step 3), own free claims (single row tests inside a window), late splitting (Corollary rows: all but K q rows are good after the fact), forced claims at x caused by plays of its partners k in N(x) (all but q*polylog(n) rows typical; OPEN, a sketch: tests F(k,y) = |N(k) & X & O(y)| with X of size q*polylog).
5. Bad rows. At every checkpoint at most q*polylog(n) rows have an error above eps. The error of a row that is not played grows only slowly, so a flagged row can be killed (n claims, n*q*polylog in total, much less than n^2) before its error doubles. While Maker plays at the row itself, the surroundings are frozen and single row tests keep the error small.
6. Stability: the group model depends in a Lipschitz way on such errors (densities D are at most 1/(beta*eta)); the constant depends on beta, eta only.
7. So S at all pairs except few per row is at most 1 - eta + small; the few others are claimed between 1 - eta/2 and 1 - eta/4.

Weak points to be examined first: step 4 (passive forced claims), step 5 (timing), step 2 (types that carry clocks), the change of the cells at checkpoints (compare measures on types by transport distance, not cell by cell), rule (1) and (2) together when f_t is small.
