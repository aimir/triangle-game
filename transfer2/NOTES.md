# From a deterministic model to the real game: a conditional theorem

Units: beta = q^2/n, "level" = Maker degree / q. Full text: `transfer.tex`. P = the model in `realgame/pfluid.h`.

## Result
**PROVED (hand proof by one AI agent; re-derived step by step by a second one, including Proposition 9 against `paper/theorem2.tex`, no gap found; no person has checked it):** if (Q)_beta holds, then q*(n) <= (sqrt(beta) + o(1)) sqrt n.
If (Q)_beta holds for every beta > 2, then q* = (sqrt 2 + o(1)) sqrt n.

**NOT proved:** (Q)_beta for any beta below what is already known.

**Limit of the result:** the model has one type per vertex, so its dimension grows with n. I did not get down to boundedly many types.
The statement (Q) of `realgame/NOTES.md`, which is about P, is *not* shown to be sufficient.

## The hypothesis (Q)_beta
Breaker wins the *label game* G_n for all large n, with q = ceil(sqrt(beta n)). The label game is played on K_n, without chance:

1. Maker claims an open pair uv. Breaker claims all threats, then has the rest of his q claims.
2. A free claim is either "aimed" (any open pair) or "random": Breaker names a vertex x and a set R of labels, and *Maker* picks the end y among the
   open partners of x with label in R. The bookkeeping number p_x(z) of every z with label in R is multiplied by 1 - 1/(number of these partners),
   provided there are at least theta of them.
3. Labels: few in total (B), at most D changes per vertex, at most r changes per turn, with r B (D+1) (n/theta) ln n = o(sqrt n).
   Bounded B, D, r and theta = sqrt(n) ln^2 n are fine.
4. Maker must be "fair". (F1) For tests that Breaker announces, his choices of y agree with uniformly random ones up to delta n. (F2) For every u, all but
   delta q vertices v have |N(u) n U_v| <= sum over w in N(u) of p_w(v) p_v(w), + delta q. (F3) v's own claims thin out every fixed set N(u) at the expected rate.
5. Maker may only play pairs with at most (1 - eta/2) q threats that were not exceptional after the last turn at their ends.
6. Breaker wins if S_uv = (1/q) [sum of p_w(v) p_v(w) over N(u) + the same over N(v)] <= 1 - eta for all open pairs at all times.

The margin is eta (for S) and delta (for fairness). No continuity of Breaker's rule is needed, no reserve for cleaning, and no bound on the
sizes of the sets Maker uses: single vertices are included.

## How the two missing steps are handled
* **Exceptional pairs.** For every u only o(sqrt n) vertices v are ever exceptional (threats above the prediction). Breaker claims, unrecorded, (E) pairs that
  become exceptional in a turn at their end u, (R) pairs with nearly q threats at the two played vertices, oldest first, (G) all pairs at vertices with too many
  exceptional partners. The new point is that exceptions at one vertex v grow slowly, because one claim changes p_w(v) by at most 1/theta.
  The cost is a small part of q per turn, paid by going from beta to a slightly larger beta'.
* **Classes.** Vertices change their labels one at a time, about n times in total, not at boundedly many common moments as assumed in
  `realgame/typed_concentration.tex`. The concentration lemma is proved for this case. Labels that record a vertex's history up to a fixed accuracy *and a fixed
  depth* satisfy the conditions (Lemma 8). Errors do not accumulate, because the rule works with the exact numbers of every vertex; labels only name the targets
  of random claims. The price: differences between vertices with the same label are Maker's advantage in (Q).

## Test of the hypothesis
Whenever the criterion of `paper/theorem2.tex` holds with beta_0, (Q)_beta holds for all beta > beta_0, with a single label (Proposition 9, proved). So (Q)_beta is true for
beta > 2.136, and the theorem gives back the constant 1.462. The same is expected, but not written out, for `paper/theorem3.tex` (2.108).

## What P does not contain (so what searches in P do not test)
1. Vertices with the same label that Maker has treated differently.
2. One special vertex v at which *all* partners are exceptional. "Few exceptions for every u" does not exclude this. Maker can produce it by raising exactly
   those neighbours of the u's that are closed to v (example in Section 8). At v the forced claims are then larger than P computes.
3. Single random outcomes, and Maker plays with fewer threats than possible.

## Open
* A proof of (Q)_beta near 2, or a Maker win in the label game. For beta between 2 and 2.136 there is no evidence except the searches in P.
* Boundedly many types. This needs a rule whose answers depend little on structure beyond a fixed depth. In general no bounded partition with constant neighbour
  densities need exist (only a rough calculation, not a proof).
* Next useful numerical test: P with hidden blocks inside each label (as in `transfer/blind.cpp`) and, at types of tiny mass, forced claims computed with
  p_w(v) as it was at the last play of u.

## Files
`transfer.tex/.pdf` statement and proof, with a list of its weakest points at the end; `check_step.py` exact test of the inequality behind Lemma 2, and of its bound
against the best adversary in six tiny cases (all fine, 40 s; not part of the proof).
