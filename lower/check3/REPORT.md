# Check of Section 1 of `counting.tex` (Theorem 1: q*(n) >= sqrt(2n) + ln(n)/1000 - C)

*Note added on publication: Section 1 of `counting.tex` is now `lower/lower3.tex`; the wording findings are repaired there. The other sections and `rate.tex` are drafts that are not in this repository.
The theorem was proved in Lean after this report was written.*

This check was made by an AI agent; the text was written by AI agents too. No person has checked either of them, and Theorem 1 is not proved in Lean.
Checked: the frozen copy `counting_frozen.tex` (md5 5eab3d1c30e43b0de364958f86ffcaa9), only Section 1. Sections 2 and 3 were not checked.

## Verdict

**Theorem 1 is correct as written.** I tried to break every line and found no false statement and no gap. The star lemma, on which everything rests, was derived again completely; it is correct, and it has no hidden condition on the size of A_0.
More is true: **every "for large q" already holds for q >= e^300, and Theorem 1 holds for all n >= 2 with C = 3** (see "The constant C").

| Part | Verdict |
|---|---|
| Sizes N_i, T_i, Delta_i, display (2) | correct, for all q >= e^300 |
| There is an open pair in every turn | correct, whatever Breaker does |
| The set Y_i, display (3) | correct |
| Case I (stopped), Case II (all steps finished) | correct |
| Bounds for p, A_0, A_1, final estimate | correct |
| Star lemma without v_0 | correct; it also follows from the version that is proved in Lean |
| Lemma 3 and the deduction of Theorem 1 | correct |

## Findings

**Serious:** none.

**Minor**
1. *C can be given.* C = 3 works for all n >= 2. This is worth a sentence, because "there is a constant C" hides that the statement is explicit. Proof below.

**Wording**

2. Say once in Section 1 that Breaker is assumed to answer all threats (otherwise Maker wins at once). Lemma 2 needs "no threat" at the moment when the star starts, and Cases I and II do not mention it.
3. Case I: the first q^(1/10) in the sum over f(w) is for the neighbours in W_j, j < i (at most Delta_j times each), the second term for the vertices v of step i (once each). One half-sentence would help.
4. "The idea": "Their number is still about alpha|Y|" - in the proof it is alpha|Y|/40 (up to rounding, alpha|Y|/32).
5. *What is superseded in `rate.tex`.* Theorem 1 there (inverse Ackermann) follows from this theorem with C = 3 for every n. Theorem 2 there does not follow completely: its first statement is still the best bound for n with about 655 to 1040 digits
   (up to about 780 digits if the exact constants 1.75 and 0.7499 are used here instead of 2 and 0.74). Theorem 3 there is an upper bound for short first phases and stays useful: it shows why the ladder needs q^(1-o(1)) turns.
6. *A better constant for free.* Lean's `star_win` gives 16 sqrt(A_0) in place of 60 sqrt(A_0) (see below). Then the loss (K+1)/4 becomes (K+1)/15, or alpha can be larger.

## 1. Section 1, line by line

Notation: a step i has t turns so far, D_i extra claims, N = N_(i-1).

- **Display (2).** ln(40/alpha) = 14.6502, so N_i >= q^(1.1 - 0.04884) = q^1.0512 and T_i >= 2.5 q^1.0512 up to rounding. Sum of T_i, Delta_i <= N_0/(4q) + 1: right.
- **Disjoint sets.** W_i lies in Y_(i-1), and Y_i in Y_(i-1) \ W_i. So a vertex of Y_(i-1) was never in a W_j with j < i, and it was played exactly once in each step before. Therefore d = i-1 in (3) is exact.
- **Open pair.** At most T_i/Delta_i <= m/2 vertices w are used up; at least N/2 vertices v are free. A claimed pair inside Y_(i-1) from step j < i has no end in W_j. So it is not Maker's, and it is an extra claim; no step before was stopped, so there are
  fewer than (K+1)mq of them per step. In step i at most T_i(q+1) pairs were claimed. The sum is at most 3/16 of N m, below 1/4. This covers a Breaker who closes one w or one v completely: such pairs are among the T_i(q+1).
- **(3) for Y_i.** A claim of step i at v is a pair v-W_i (at most m of them exist) or extra (at most alpha q for the chosen v). The number of v with more is at most 2D_i/(alpha q) <= 2(K+1)q <= T_i/2. Claims made before v is played are counted too.
- **Case I.** Every Maker edge of step i has exactly one end in W_i, so the sum of d grows by t. Claims that meet W_i: at most tq - D_i, and at most m^2/2 of them count twice. So the sum of z grows by at least D_i/q - m^2/(2q). If Breaker claims less than q pairs, it grows more.
  The start value is >= 0 by (3). Average >= K+1-alpha/2: right.
- **Double counting for A_1.** Neighbours of w in W_i: one in each W_j, j < i (because w is in Y_(i-1)), and at most Delta_i vertices v. A vertex of W_j has at most Delta_j neighbours from step j on (its other neighbours are in older W_k, not in W_i), a vertex v has one in W_i. The sum of c over all vertices is at most 2 N_0 q. The choice of x by the average
  of z - (m/F) f gives both bounds at once. A_1 = O(q^1.3), and A_1^(2/3) = O(q^(13/15)): right. The degree d(x) <= K + q^(1/10) is important: it makes d^2/2 in Psi small (see "Programs").
- **A_0 and p.** P contains W_1,...,W_i. A claim of step j <= i without an end in P does not meet W_j, so it is extra in step j. Claims that meet some W_j are not in A_0. In the star Maker never plays a vertex of P, so such claims matter only at Maker neighbours of x, and there they are counted in A_1.
- **Case II.** Same counts; |Y_K| >= q is enough for the choice of x.
- **Final estimate.** 3/2 + 1/4 + alpha/2 - K(3/4 - 3 alpha). All other terms together are below 10^(-12) q already at q = e^300.
- **Deduction.** q >= sqrt(n), ln q >= (ln n)/2, 0 <= q - h <= sqrt(2n), q* >= q + 1 > sqrt(2n) + h: right. q* is the smallest q for which Breaker wins, as in Lean.

**Nothing is assumed about Breaker.** Kinds of claims in step i: meets W_i once / twice (inside W_i) / not at all. The last kind is "extra", also if it lies between W_j and Y, inside Y, between two old sets, or far away; also the forced answers v-v' (v, v' neighbours of the same w) are extra.
All three kinds are bounded without looking at the reason. Unused claims only help Maker. An unanswered threat loses at once.

## 2. The star lemma, derived again (no v_0)

Maker plays x y_j with y_j outside P, waste and degree at most 3 times the average. L = open partners outside P, u = q+1-d.
1. *One turn.* Of the d pairs y_j-N_j none is Maker's (else he has a triangle), w_j are Breaker's, so d - w_j must be answered. With g_j further claims away from x: L' >= L - 1 - (q - d + w - g) = L - u - w + g. So X = L - u(u+1)/2 satisfies X' >= X - w + g.
2. *Start.* L_1 >= n - p - c(x), and the algebra gives X_1 >= Gamma by (1).
3. *Pairs inside R_j.* At most A_0 + G_j: old claims inside R_j have no end in P; answers contain y_i, which is not in R_j. So f_j <= 6(A_0+G_j)/L_j.
4. *Pairs R_j-N_j.* At most A_1 + G_j + sum of f_i (i < j): made during the star (then it is one of the g), or before the star at an old neighbour (A_1), or before the star at some y_i (then both ends were in R_i, counted in f_i). Nothing is missing.
5. *Induction W_j <= (Gamma+G_j)/2.* It gives L_i >= (Gamma + G_i + u_i(u_i+1))/2 with different integers u_i. The sum of 1/(s+u(u+1)) over all integers u is (pi/c) tanh(pi c) with c^2 = s - 1/4, at most 3.25/sqrt(s) (the text uses 5). Then W_(j+1) <= 30A_1/sqrt(Gamma) + 1800A_0/Gamma + 1800 + G_j/2 <= (Gamma+G_(j+1))/2.
6. *End.* L stays positive and falls in every turn, so some threat is not answered.

*Is A_0 of order (ln q)^2 q^2 allowed?* Yes. A_0 enters only through 1800 A_0/Gamma <= 30 sqrt(A_0), and this is true for every A_0 >= 0. There is no condition A_0 <= const q^2, and p is subtracted from the number of partners from the beginning.

*Second, independent support.* `star_win` in `formal/TriangleGame/Lead/Star.lean` (no `sorry` in that folder; I did not compile it again) can be used on the board V' = (V \ P) u {x} u N(x), which has n' = n - p + 1 + d(x) vertices. Claims outside V' are simply lost for Breaker.
There T <= A_1 and F <= 2A_0, so Maker wins if n >= (q^2+3q)/2 + 1 - Psi(x) - 3d(x)/2 + p + (m0^2 + m0 + 1 + 8A_1/m0 + 64A_0/m0^2) for some m0 >= 24. With m0 = max(24, (8 sqrt(A_0))^(1/2), 2A_1^(1/3)) the bracket is at most
601 + 16 sqrt(A_0) + 3A_0^(1/4) + 8A_1^(2/3) + 2A_1^(1/3) <= 4000 + 60 sqrt(A_0) + 16A_1^(2/3). So the lemma, in the form used here, follows from the Lean theorem and this remark about V'.

## 3. The constant C

Let l = ln q >= 300 and K = floor(l/300) >= 1, so 14.6502 K <= 0.048834 l.
N_i >= (alpha/40)^i N_0 gives ln N_i >= 1.0511 l, and ln T_i >= ln N_(i-1) - 13.734 - (rounding) >= 1.0511 l + 0.9. So (2) holds, and 16K(K+1) q <= N_(i-1), 4(K+1) q <= T_i hold with a factor above 10^5 to spare.
16 (16/alpha)^(2/3) q^(-2/15) < 10^(-12) at l = 300 and it falls with l. So Lemma 3 is true with q_0 = e^300.
For ln n >= 1499 let h = ln n/1000 - 3 and q = floor(sqrt(2n)+h). Then ln q >= (ln n)/2 > 749, n >= q^2/3, and h <= 0.74 floor(ln n/600) - 2 (smallest difference 0.68). h may be negative here; q^2/2 - hq <= (q-h)^2/2 <= n is still true. So q* > sqrt(2n) + h.
For ln n < 1499 the star gives q* >= sqrt(2n-2) - 3/2 >= sqrt(2n) + ln n/1000 - 3.
Lemma 3 beats the star from K = 1 on (q >= e^300, n with about 261 digits), and it beats sqrt(2n) from K = 3 on (q >= e^900, about 780 digits).

## 4. Consistency with other results

- *`rate.tex`, Theorem 3* (T <= q/150: Psi <= (3 + 10 ln(3T)/ln(q/T)) q). No conflict. The ladder needs N_(i-1) >= 16K(K+1) q for an open pair and T_i >= 4(K+1) q for the bad v, so it needs more than q turns. For T <= q^(1-c) that theorem allows only a constant lead, for T = q/150 about 2 ln q; the ladder gets about (ln q)/300 after q^1.1 turns.
- *The game with saved claims* has the star as exact threshold (cited in `gap.tex`). So the proof must fail there, and it does: "at most tq - D_i claims of this step" and the count at x in the star are false if Breaker brings claims from earlier turns.
- *Upper bound* sqrt(2n) + O(n^(1/2-c)) (`polyrate`): no conflict.
- *Exact small values* (`small_cases.log`): q*(8) = q*(9) = 3; the theorem with C = 3 says at least 1.00 and 1.24. The star alone gives the theorem for these n; checked for 2 <= n <= 200000.

## 5. Programs (all written for this check; `check.py` and `ladder.cpp` of the authors were read only afterwards)

| Program | What it does | Result |
|---|---|---|
| `large_q.py` | every "for large q" with all roundings and no O(..), for ln q from 300 to 20000; the deduction with C = 3 | 0 violations; smallest reserve in the final estimate 0.26 q |
| `star_constants.py` | the sum over 1/(s+u(u+1)), the last inequality of the star lemma, the comparison with `star_win` | 0 violations |
| `compare.py` | crossover with `rate.tex` and `lower.tex`; small n | see findings 1 and 5 |
| `ladder_check.cpp` | the ladder turn by turn against 14 Breakers: open pair, number of open pairs, (3), sum of z over W_i, D_i, bad v, choice of x, A_0, A_1, both cases | 210 games (56 of them real games with all threats answered; 75 end in Case I, 135 in Case II), 0 failures |
| `ladder_mutants.log` | negative control: Breaker with 2q claims; Maker without the stop rule | all 6 runs fail, as they should |
| `star_check.cpp` | real star games with A_0 = q^2, 4q^2, 16q^2 in 6 shapes (clique, random, bipartite, few full vertices, many cliques), 6 Breakers, q = 100 and 200; the four bounds of the proof after every turn | 234 games with the constants of the text and 216 with 600 + 16 sqrt(A_0) + 8 A_1^(2/3): Maker always wins, no bound is broken |
| `star_reserve.log` | the same with Gamma = c sqrt(A_0) only, where Maker takes the worst y that he may take | Maker fails in some games for c <= 4 and in none for c = 6. So a term of order sqrt(A_0) is really needed, and 60 is generous |

The Breakers of the ladder: all claims at w; all at v; v closed to W_i and the rest at w; W x Y closed evenly; as many v as possible spoiled with more than alpha q extra claims, always just below the stop rule; every v as low as (3) allows; pairs between played v (they count twice);
pairs inside W_i (they count twice); no claims at all; one w after the other closed; one v after the other closed; pairs inside Y for later steps; a random mixture that does not use all claims; everything far away. Maker takes a random allowed pair, or the v with the most claims, or fills one w after the other.

*Limits.* The constants of the text (alpha = 1/57600, q >= e^300) cannot be simulated. The ladder runs use alpha = 1/4, 1/8 or 1/16, K <= 3, and T_i = alpha N/4 or alpha N/16, and check the same inequalities with these constants. For K >= 2 the degrees Delta_i are larger than q at these sizes, so these runs
only count (threats are ignored, which is allowed for the statements (2), (3), A_0, A_1). In the runs with K = 1 all threats are answered. There one sees why Delta_i <= q^(1/10) matters: with d(x) = 129 at q = 2000 the forced answers alone give z(x) = 4.1, but Psi(x)/q = -0.03.

## 6. What was not checked

Sections 2 and 3 of `counting.tex` (upper bound for leads, reserve); the literature; the Lean files were read but not compiled again; the simulated players are heuristics and not optimal.

To repeat: `python3 large_q.py`, `star_constants.py`, `compare.py`; compile the two C++ files with `g++ -O2 -march=native -std=c++17`, then `run_ladder.sh BINARY`, `run_mutants.sh`, `run_star.sh BINARY main`, `run_star.sh BINARY rest`, `star_summary.py` (about 30 minutes on one core).
