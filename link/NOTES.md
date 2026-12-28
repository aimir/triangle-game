# From model P to the real triangle game

Units: beta = q^2/n, level = Maker degree / q, zeta = sqrt(1-2/beta). "th(uv)" = threats created if Maker claims uv. Full text and proofs: `link.tex` (`link.pdf`).
Every statement is marked PROVED, NUMERICAL or HEURISTIC. PROVED means: hand proof by one AI agent, then checked line by line by a second AI agent, which found no gap. No person has checked it.

## Short answer
* **The goal "a winning rule in P for beta implies q*(n) <= (sqrt(beta)+o(1)) sqrt n" is not reached.** No implication from a statement about P alone is proved, and no new bound for q*.
  The obvious way to prove it (round states to labels, claim uniformly inside label classes) is shown to fail (item 4).
* **The intermediate goal is reached in the real game**, in two versions (items 2 and 3), by a direct argument that does not use P.

## What is proved (all in the REAL game, for fixed beta > 2, n large, no banking)
1. **Mixture lemma** (Section 1 of the tex). PROVED. Given N functions on the pairs with values in [0,1] (for example indicators of sets), ln(2N) <= kappa^3 n/(8q), and in each turn a probability distribution mu_t on the
   pairs that were open before Maker's move, Breaker can choose his free claims deterministically so that every set has at all times received at least (1-2 kappa) sum_t g_t mu_t(set) + (prescribed claims in the set) - kappa n claims.
   With mu_t = the pair uv just played: ALL sets containing uv are served fully at the same time. No labels, no chance. Corollary: every degree stays <= (1-zeta+o(1)) q against every Maker, as long as Breaker can answer all threats.
2. **Theorem A** (Section 2). PROVED. Breaker knows nothing. Maker has no triangle as long as at most zeta^3 n/216 vertices have degree >= zeta q/8. Hence
   (a) no triangle in the first (zeta^4/3456) n^(3/2) turns, a constant share of the whole game; for beta < 2 Maker wins within q turns;
   (b) no triangle ever, if all Maker edges touch a set A of at most zeta^4 n/1944 vertices. **Breaker need not know A.** The constant tends to 0 as beta -> 2.
3. **Theorem B** (Section 3). PROVED. Absolute constant: |A| <= n/10 (any c < 1/8 works) for every beta > 2. **Breaker must know A** (or a superset with at most n/10 vertices) from the start.
   In 2(b) and 3 the edge that would complete a triangle may lie anywhere; Breaker closes every threat. This is the class for which 2 is the sharp value of beta (one star).
4. **Proposition (rounding fails)** (Section 4). PROVED. Labels = degree history up to a mesh m/q, free claims uniform among the vertices with equal labels. For 2 < beta < 8/3 Maker beats this Breaker with probability 1-o(1), with two star centres raised in
   alternating blocks, for EVERY m with 2 <= m <= eps(beta) q. So the rounding error does not go to 0 with the mesh. In P the same plays are two types and the pure rule is safe.
   NUMERICAL (`two_centres.cpp/.txt`, an idealised simulation that ignores the noise of round 0, one seed, n = 4*10^6): Maker wins at beta 2.05, 2.3, 2.6 for meshes .05, .01, .0007; at 2.75 and 3 only for the coarse mesh .05, not for the finer ones. This agrees with 8/3 for small mesh.

## Where P and the real game differ
* **P tells Breaker which set is raised.** `pfluid.h` splits the groups before the free claims of a play are made, and small_heavy.tex takes "the final partition from the start". In the graph the vertices of a set are played one after the other,
  and Breaker does not know which vertex is next. So "a pair i x j stays uniform" is spoiled already by the order of plays inside a class.
* **The density bound of P has no counterpart.** In small_heavy.tex the density between two types stays below 120, because free claims of a play i x j fall on i x j. In the graph one vertex can be joined to Theta(q) vertices of A before a positive share of its pairs to A is closed.
* **Two properties are needed together:** (N) every vertex and every pair (vertex, class) gets the number of claims that P predicts; (R) for all but few v the number of open pairs from v to N(u) is at most the sum of the survival probabilities.
  The mixture lemma gives (N) with error o(n), but its claims are not random. Uniform typed claims give (R) (`realgame/typed_concentration.tex`, `transfer2/transfer.tex`), but fail (N) by the Proposition. I have no strategy with both and without loss.
  This is what remains between P and the real game. If a rule had both, the cleaning argument of `transfer2/transfer.tex` might finish the proof (HEURISTIC, not worked out).

## What failed
* **Absolute c with A unknown.** Maker's edges give Breaker online a cover C with |C| <= 2|A| (add both ends of each uncovered edge; easy). But a vertex a that is already late (level 1-theta) may have an open pair to a vertex that joins C later and is then raised to theta;
  Theorem B closes a x A early and so avoids this only because A is known from the start. Repair would need: open pairs of late vertices spread evenly (random claims), and payment for a vertex that got only a part of the claims before it turned out to be a star. Not done.
* **"Each claim that closes a pivot p to A is paid by the leaf a."** This accounting gives a loss of order c^2 q^2 for hidden subsets of A and looked like a Maker win above beta = 2. It is wrong: one claim serves both its ends. The mixture lemma removes the loss. So this is NOT evidence against sqrt 2.
* **Random claims with individual rates for every pair, without labels.** Then the union bound of transfer2 (Lemma "whp"(b)) needs a separate rounded value for each of k*q pairs and does not close. Freezing the survival probability of claimed pairs gives a true bound, but one that stays at about 1/2 or more (HEURISTIC).
* Rule N of `allplays/` is not used (it has been beaten in P).
* HEURISTIC, not used: if all vertices of a class made their plays in step, splitting off hidden subclasses would cost at most about (mesh)*ln(1/smallest mass) in total. The Proposition shows that "in step" cannot be assumed.

## Weakest points for a referee
1. The mixture lemma: the inequality m_t <= e^(omega g) m_(t-1) and the three cases. Potentials of completely claimed sets are kept, not set to 0 as in theorem2.tex. `check_mix.py/.txt` tests the monotone quantity on 300 random tiny games (NUMERICAL, no violation); the final bound itself is far from tight there.
2. Theorem B, Lemma "fin": N(z) is inside A for z outside A, and a neighbour a' of z with aa' open was unfinished already when a'z was played. The whole theorem rests on this.
3. All results are asymptotic: sqrt n must be at least of order zeta^(-6) ln n with a large constant. Theorem A was not simulated. Theorem B: see the next section.
4. If the winning edge also had to touch A, the problem would be a different and easier one. The theorems do not need this restriction, but the sharpness remark does.
5. The Proposition is about one family of rules, not about the best Breaker.
6. Theorems A and B do not improve the constant 1.452 for the full game.

## Check by the second agent
* Re-derived: the mixture lemma (all three cases, and the start value 2N), Lemmas "lev", "two" and "fin" with their constants (.21 comes out as .208), Theorems A and B, the corollary, and the count behind 8/3 in the Proposition.
* `simB.cpp/.txt` (NUMERICAL): the strategy of Theorem B on real boards with n = 700, |A| = 70, three simple Makers. At beta 1.7 Maker wins (control), at 2.1, 2.3 and 2.6 the threats stay below .72 q. With n = 500, beta 2.6 and |A| up to n Breaker also survives, but these Makers are weak and the theorem says nothing there.
* A separate test of the monotone quantity in the mixture lemma on 60 random small boards with prescribed claims and mixed distributions: no violation.
* **A way to read Theorem B:** let c(beta) be the largest share |A|/n of a known set for which Breaker wins. The conjecture is c = 1 for every beta > 2. Theorem B gives c >= 1/8 (up to any small loss) for every beta > 2, theorem 3 of `paper/` gives c = 1 for beta > 2.1082.

## Files
`link.tex/.pdf` statements and proofs. `check_mix.py/.txt`: `python3 check_mix.py`, a few seconds. `two_centres.cpp/.txt`: `g++ -O2 -o two_centres two_centres.cpp`, arguments beta, n, mesh. `simB.cpp/.txt`: `g++ -O3 -o simB simB.cpp`, arguments in the first line of the output.
