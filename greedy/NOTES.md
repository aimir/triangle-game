# A greedy rule for the real board: what is proved, what is false, what is missing

Written by an AI agent. All proofs are in greedy.tex and were checked by their author only; nothing here was refereed.
Labels: PROVED (complete argument on the real board, all Maker strategies, n large) / PROVED (fluid) (a statement about one idealised position) / NUMERICAL / HEURISTIC / OPEN.
Notation: ../pairrule/NOTES.md. beta = q^2/n, C(a) = vertices closed to a by Breaker, zeta = sqrt(1-2/beta), g(s) = beta h(s) for (T).

## In short
The rule is: answer all threats, then always claim the open pair whose claim lowers a fixed potential most. Nobody has to know groups for that. The greedy part of the argument is sound: greedy is as good as any answer that is good on average, provided the largest value does not jump from turn to turn. So everything depends on the static inequality: at every position there must be one (spread) answer that repairs all functionals at the same time.
With the functional behind (T), even together with all row inequalities, this is false for every beta > 2, not only near 2. The reason is always the same: a set B of vertices is closed to all partners of j, but still open to j. When i plays j, the forced claims at i are wasted for all pairs (i, b). (T) does not see this. Without this effect (T) would be enough for every beta > 2.

## Question 1: the greedy lemma
* PROVED (Theorem "Greedy lemma"). Phi supermodular and non-increasing in the claims of a turn, benchmark A <= max V over open pairs, at least cq free claims f. If in every turn N <= (1-eps) f A(before) + a, and A grows by at most a factor 1+eps*c per turn, then Phi + qA grows by at most a per turn. The case "fewer than q open pairs have a large V" is included: then the largest V of the next turn is small. V may be the global maximum, it need not be V_ij.
* PROVED. If the number of free claims is the same in all turns, no growth condition and no eps is needed.
* PROVED (abstract weights). Without the growth condition the lemma is false: Maker alternates plays with many and with few threats, all hypotheses hold at every position for every move, and Phi grows exponentially in q. OPEN whether such a cycle exists for potentials made of pair counts.
* PROVED. For potentials with S the value V itself does jump (a claim uv with v a partner of b is worth n/q times a normal one, and this appears in one turn). A benchmark that does not jump: the larger of (the W-part of V at single pairs) and (averages of V over at least L q open pairs).

## Question 2: the static inequality
* PROVED. "True for all weights" is the same as "one probability on the open pairs repairs all functionals at once" (minimax). A criterion for a win for general families of functionals is Theorem "Criterion".
* PROVED. Rows only: pure greedy wins for beta > 8/3 (the known Glazik-Srivastav bound, short proof).
* PROVED. Pairs only, functional W/n + 2 S/q: the static inequality holds at all positions, pure greedy wins for beta > 4. And 4 is sharp for all functionals W/n + g(S/q) with concave g.
* PROVED. (T) and all rows as the only invariants: for every beta > 2 and every level s0 < 1 - zeta there is a legal position where all of them hold without error, and from which Maker forces a violation of (T) of size const*n at a pair with S >= s0 q within const*q turns, whatever Breaker does. So asking for (T) only at pairs with large S does not help either. The constants are tiny. This does not show that Maker wins, or that the greedy rule gets into such a position.
* PROVED, conditional. For every beta > 2: if (T) is supplemented by (D): |N(i) & O(j)| + |N(j) & O(i) & C(b)| <= S_ib + small*q for nearly tight pairs ib, then greedy wins. (D) itself cannot hold exactly near beta = 2 (the pair rule violates (T) below 2.0516 in the group model), so an averaged form is needed.
* PROVED (uses ../paper/theorem3.tex and its computer certificate). The random hedges of theorem 3 can be replaced by claims that minimise an explicit potential. This gives a deterministic strategy without groups for beta > 2.10814: a test of the method, NO new bound. Its functionals look at |A & O(v)| for all sets A of eps*q or more vertices.
* No proof for any beta < 2.108.

## Question 3: late splitting
* PROVED (fluid), one step of splitting, weights equal on the pairs (i, b): if the closings of k stay in J2, where k plays, the static inequality holds for all beta >= 2, all y and m1. If they go to J1 it fails for a wide range (beta near 2, x near 1 - zeta: for all m1 > about 2 zeta).
* NUMERICAL (small search, 5 to 8 groups, beta 2.02 to 2.2): the greedy rule for (T) closes k to J1 first, that is the bad choice, but the damage stayed small. Largest violation of (T) seen .0044, S stayed below 1.
* OPEN: several steps of splitting.

## What is missing near beta = 2
(MS) in Section 8 of greedy.tex: along the plays of the greedy rule, N_ij <= (1-eps)(q-S_ij) A + small. By the theorems above it implies a win. The part that can fail is (M) there: forced claims i-N(j) wasted because N(j) is closed to a flat set B. Needed: an invariant that says "v is closed to a large part of B only if vertices like B have played at vertices like v", in a form that survives late splitting.

## Failed or weak attempts
1. "Rows change only by 1 + O(kappa/q)" (../pairrule/IDEAS.md, B1): not true for V because of the spikes. Repaired by the smooth benchmark.
2. V_ij alone as benchmark: hypothesis too strong near beta = 2; averages over similar pairs are needed.
3. Pair functionals with a constant share of spread claims at both ends: best beta about 2.657 (NUMERICAL, one family), almost nothing below 8/3.
4. Derandomising theorem 3 with tuples of bounded size instead of all sets A: HEURISTIC. The moment bound leaves n^(-const)*n exceptional vertices instead of O(log n), and closing them in time was not worked out.
5. Candidates for the missing functional: |N(k) & C(b)| for open kb, averaged over b. It cannot simply be kept small, since b must be closed to a constant part of all vertices and Maker may choose the partners of k there. HEURISTIC: charge every closing to a play of similar vertices.
6. HEURISTIC: only vertices with many (a constant part of n) nearly tight partners matter, since a few tight pairs can be claimed themselves (cleaning as in theorem 2).

## Least trusted steps
The bookkeeping of the bad position (Theorem "bad", list of all pair types). A small script confirmed the list and the number of claims for six parameter choices (NUMERICAL, not kept). Then the replacement of the random hedges, which leans on the exact form of the lemmas in theorem 2.
