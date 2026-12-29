# Referee report on `lower.tex`

**Verdict: the theorem and both lemmas are proved. I found no serious gap.** There are four small points of wording (below). The corollary is right if the
cited theorem of Lüderssen, Nießen and Rathke is right; I did not look that paper up. The final remark should be weakened a little.
This is a check by one AI agent, by hand and with the scripts in this folder. No person has checked it, and nothing is in Lean.

## What I checked

| Place | Question | Result |
|---|---|---|
| Lemma "Falling behind", first turn | Can one claim count at both a and b? | No, the only such pair is Maker's. So c(a)+c(b) ≤ q |
| same, recursion | Can Breaker's answer influence it in another way? | No. y is untouched, so c(y)=0 before. The only pair with both x and y is Maker's. Claims elsewhere only make z(x)+z(y) larger. Answers to threats are claims at x or y and are counted |
| same, new vertex | Is there an untouched y? | Yes. i turns touch at most 2i(q+1) < n vertices |
| same | d(x) ≤ T, c(x) ≤ q(d-1+2^-T) | Right |
| Lemma "The star", (step) | Is every claim of Breaker counted once? | Yes. A claim is an answer y_j v, or contains x, or is counted by g_j. If y_j has a Maker neighbour v outside the star, then xv is one more threat; answering it is a claim at x, so it is covered (small point 1) |
| same, (X) | X_{j+1} ≥ X_j - w_j + g_j | Right, also for u_j ≤ 0 |
| same, (w) | At most A+G_j closed pairs between R_j and N_j | Right. Answers in earlier turns have both ends in N_j; claims at x are not such pairs; free claims yv are in G_j. Smallest ≤ average |
| same, induction | Which G is used where? | Right. w_i uses G_i ≤ G_j for i ≤ j, W_{j+1} is the sum over i ≤ j, and at the end G_j ≤ G_{j+1} |
| same | u_i different, may be negative | u_{i+1}=u_i-1, so they are different integers; u(u+1) ≥ 0 for all of them |
| same, constants | 5, 10, 50, 150 | Right. 5: the worst case s=4 gives 4.25. 150: one needs A^(2/3) ≥ 27.21, and 150^(2/3)=28.23 |
| same, end | Why must Breaker fail? | L_j is positive in every turn but falls by at least 1. So Breaker cannot answer all threats for ever |
| Proof of the theorem | Arithmetic | Exact check for all d_0 ≤ T: right |
| same | n > 2T(q+1) | Right, checked for q=150..300000 and powers of 2, and by hand for T ≥ 38 |
| same | Passage to the first statement | Right, but see small point 2 |
| same | Monotone in q, definition of q* | Fine, because Breaker may claim "at most q" |
| Corollary | Density 0 | Right. For each integer m the bad n have √(2n) in an interval of length η → 0 |
| Remark | Justified? | Only for the plan "short first phase, then a star" (small point 3) |

## Small points

1. **Star lemma.** Add: "If y_j has other Maker neighbours, there are more threats. They contain x, and we do not need them." Also say that the induction is
   over the turns in which Breaker has answered all threats.
2. **"Let n be large" and "make C so large".** "Large" depends on C, so this reads like a circle. Repair: first fix a C that works for all n ≥ n_0, then
   enlarge it for n < n_0 (the statement only gets weaker). Or, nicer: where η ≥ 1.6 the star bound already gives the claim.
   Numerically C of about 8 is enough for large n.
3. **Remark.** "Maker cannot get more than this" is shown only for a first phase of o(√q) turns *followed by a star*, not for all ways to play. The
   argument also leaves out an edge between two new vertices. (It is harmless: both ends then have z ≤ 1.) Suggested text: "With a first phase of o(√q) turns and then
   a star Maker cannot get more than this. ... Then every further edge has a new end; if the other end is old, Breaker pays there."
4. **Size of n.** The condition (1) is better than the plain star only from q ≈ 361,550 on, that is n ≈ 6.5·10^10. The text should say so.

## Consistency

* **Small boards.** The exact values for n=4,...,9 are equal to the star bound. The theorem says nothing there (q ≥ 150). Without the error term it would be false:
  √18 - 1/2 = 3.74, but Breaker wins (9,3).
* **Upper bounds.** The new bound is below √(2n), so there is no conflict with √(2n)(1+o(1)).
* **Saving.** The proof does break, as it must. The first wrong step is "α+α' ≤ q" in the first lemma: a Breaker who waits can spend Tq claims in turn T and bring
  all T+1 vertices of Maker's tree to z = T/(T+1), which is less than 1-2^-T for T ≥ 2. The second is "at most q-(d_j-w_j)-g_j claims at x" in the star lemma: the saved
  claims also go to x. In `saving_break.log` Maker's plan gains 0.90q to 0.99q over the star without saving (q=150 to 3000), and exactly 0 with saving. For
  q=500000 and the smallest n in the theorem, the plan wins without saving and loses with saving.

## Attack on the star lemma

`star_attack.cpp` plays the star on a real board. Breaker starts with A closed pairs: cliques, several cliques, complete bipartite graphs, profiles with growing waste. He
keeps the bad partners for the end and may make free claims off the centre; ties go to Maker or to Breaker. q=150, 300, 500, and A from 600 to 100,000.

* Best for Breaker: complete bipartite graphs with sides of about A^(1/3)/1.4 and 1.4·A^(2/3), all ties for Breaker. He then needs a slack of about **0.94·A^(2/3)**. The lemma allows 10·A^(2/3).
  Cliques are weaker. Free claims off the centre never improved his best result.
* So the exponent 2/3 in the lemma is right for arbitrary earlier claims if Breaker may decide the ties (the lemma allows any choice), and the constant 10 is about ten times too large.
* `relaxed.py` gives Breaker everything that the proof allows (waste (A+G_j)/L_j in every turn). Even then the slack is at most 0.26·Γ.

## Can the constant 1 be improved? (IDEA, NOT A RESULT)

*Added later: this section is replaced by `lower2.tex`. The two sentences at its end ("I see no way past 2", "nothing here says that ... is unbounded") are out of date: `lower2.tex` gives a proof that q\*(n) - √(2n) is unbounded. That proof has not been checked by anybody else yet.*

I think so, with a first phase of about 4√q turns. This does not contradict the remark, which is about o(√q) turns. Let Ψ(v) = q·d(v) - c(v) - d(v)²/2. Up to small
terms Maker wins the star at v if n ≥ q²/2 + 3q/2 - Ψ(v). The present proof reaches Ψ = q.

1. After the log q turns, play k = 2√q edges from x_1 to untouched vertices (set Y_1). Breaker must pay almost everything at x_1. If he makes q/2 free claims elsewhere, Ψ(x_1) reaches
   1.5q and Maker plays the star there.
2. Take a y_1 in Y_1 with few claims and play k edges from y_1 to untouched vertices (set Y_2). Again Breaker can make at most about q/2 free claims elsewhere.
3. Y_1 × Y_2 has about 4q pairs, and Breaker could close only about q/2 of them. So there is an open pair y y' whose ends both have Ψ ≥ q - O(√q). Maker plays it. Now both ends have 2q minus
   their share of q new claims, so one of them has **Ψ ≥ 1.5q - O(√q)**.
4. The star lemma needs a finer count, because now A is about q^1.5 and Γ would be of order q. Maker avoids the O(√q) vertices touched before. Then the many claims made at those
   vertices matter only through the old neighbours of the centre. I get a total loss of O(q^(3/4)).

This would give **q\*(n) ≥ √(2n) - O(n^(-1/8))**, that is 1.5 instead of 1. `idea_longer_phase.py` tries a small family of Breakers against steps 1 to 3: the worst value was
Ψ/q = 1.38, 1.455, 1.478 for q = 400, 2500, 10000, in line with 1.5 - 2.4/√q.

Repeating step 3 with sets of vertices at level a and new vertices at level 1 gives the level 1 + a/2, which tends to 2. With q^(1-ε) turns this could give √(2n) + 1/2 - o(1). I have checked
this second part much less. I see no way past 2 with o(q) turns, and nothing here says that q\*(n) - √(2n) is unbounded.

If this is worked out, the last sentences of the remark must change.

## Files

`check_ineq.py` (all inequalities), `star_attack.cpp` and `relaxed.py` (star lemma), `saving_break.py` (saving), `idea_longer_phase.py` (the idea), each with its log.
I looked at `star_sim.py` but did not run or check it.
