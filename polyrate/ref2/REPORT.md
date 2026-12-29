# Attempt to break the smooth-row step of `polyrate/sqrt2_poly.tex`

Scope: Part II, "Smooth rows" (B:seccls), "Single vertices" (B:seclast), "The table" (B:sectab, B:sys), and the hand-over to
Part I (B:secrows). This was a search for conceptual errors from the statements, not a line-by-line reading. Line numbers refer to the text
as it was on 29 December 2026.

**Verdict: I could not break the step. No SERIOUS item.** One SMALL item (line 183) has to be corrected all the same: read literally,
it contradicts the theorem.

How independent this is: the plan was to derive everything from the statements first. I kept to it for B:bulk, B:pair, B:last (b)-(d), B:sys
and B:rows. But I had already seen the proofs of B:cal, B:sets, B:load and B:smooth, and the list of tests F^1-F^5 of B:last, when I made my derivations.

## (a) The tests depend on the smooth rows. Is calibration legitimate? — Yes

What is needed: Lemma B:bulk and Proposition B:pair for the relations P^i_u and {1/phi(q_u) > level} in P-hat^i_u, where u = u_{s^0}.

A test has to be a rule whose value at turn t is known before turn t, and the family has to be fixed before the game. For the bulk tests the
relation P is a *parameter*, a fixed subset of V x V. "The relation that turns out to be relevant" is one of the parameter values, so nothing has to be
known in time. The only question is the number of values:

| datum | number of values, as a logarithm |
|---|---|
| tau^s_x(b_i), all x, i | n R_1 * 2 ln n |
| u, given the tau's: a path of at most m/eps^2 steps; each step names a component and either two vertex sets (2n bits) or a self-test and a sign for each x (n bits) | C_* n |
| cell i, level, time s | O(ln n) |
| relations put together from one set of J_s(x) for each x | n * C_* ln n |
| other parameters (X, t_x, r_y, a_y, signs) | C n ln n |

Two points on which this depends, and both hold:
* K_s depends only on the tau's, not on the true rows. So the starting point and each projection are determined by data already counted.
* A self-test inside a step is a function of the current u_k. It costs O(ln R) bits (plus signs), not the n^2 bits of a general relation.

Total C_* n ln n. The first error term is n^{1/50} q * C_* n ln n = n^{1.52+o(1)}, far below n^2; the error that decides is A_F/j_0 = n^{2-1/100}.

There is no circle in "P depends on u and u must pass the test P": the energy decreases by eps^2 in every step, whatever the test was, so
the process stops, and at the stop u passes the tests made from u itself.

## (b) The single vertex x*: are the sets J known at s^0? — Yes

My derivation: v is computed from the row at time t*, so Breaker does not know v at s^0. What he needs is a *list* that contains v. The list
V_{s^0}(x) consists of the end points of all paths (component, test, sign) of length at most m/eps^2. The tests are the 3nR_1+1 functions of H_u and at most
4R_1^3 self-tests, so there are n^{C_*} paths. The list uses only x, u_{s^0} and tau^{s^0}, all known at s^0.

The one place where knowledge of the future could enter is the convex set: the true row at t* has to lie in K_{s^0}(x*), which is defined with
the clocks cut off at s^0. I checked (K3): a pair closed in turn T has tau_x(b_{i-1}) <= T/(nq) <= tau_y(b_j), and this survives the minimum with s^0/(nq) on both sides.
(K1), (K2) hold at every time.

Then for every J on the list there are the flags at s^0 (closings before s^0) and the row tests F^2-F^5 (closings from s^0 on). Number of row tests: checkpoints * n * R_1 * n^{C_*},
logarithm C_* ln n. Error for one row: n^{1/50} q C_* ln n + n^{1/100} q n^{0.47} + n^{0.99} = o(n).
Functions known only at t* (such as D(x*,.) in S and U) enter only through the cut norm of w-u or through H_u; there no test fixed in advance is needed.

## (c) Every product, written out — the list of tests is long enough

Want: the sum of e^i_u over P = P^i_u is at most (C/R)|P| + error * n^2. True functions without mark, smooth ones with #. "avg" is Lemma B:avg.

| term of e^i_u | first exchange (inner sum, or already smooth) | second exchange (outer sum over y) |
|---|---|---|
| H#^i | - | 1_P |
| rho# D#^{i'j} | S_T -> S_s(x,y;i',j) (B:Srep), S_s -> S# (avg (b)), level (B:lev, avg (a) with v=1); all this is multiplied by the *true* D <= C_0 | 1_P rho#^{i'j} |
| H#^{i'} U#^{i'} | D~_T >= D^{<=j-1}, open at T >= H^{i'}, then U -> U# (avg (b)); multiplied by the *true* H <= 1 | 1_P U#^{i'} / C_0^2 |
| T4: H#^i on P-hat | - | 1_{P-hat} |
| T4: q# | D^{<=i}D^{<=j}: avg (b), added over the at most R_1+1 values of j | no exchange, bounded weight |

The order matters and is right in the text: first the factor that will become part of the test is made smooth while the other factor is still true
(only bounds on that factor are needed), then the remaining true factor is exchanged by a self-test. In no line is there a product of two noisy
true functions of y that would have to be replaced at once.

For x* the same table holds with one more step for functions of the partners: time t* -> s^0 (cost omega_y, or the right sign), s^0 -> u (avg (a), with v a function known only at t*; allowed),
and then x*'s row -> v by H_u, for *every* y. H_u contains exactly the four kinds needed: 1 (level), H^j(y,.) and D^{<=j}(y,.) (S and q), D^{<=j}(.,y) (U).

Double counting: free claims and closings by a play at x are different pairs, so together they are at most the sum of 1-H^i over P. Fine.
"At almost every point" is a consequence: mu|P|/2 <= error n^2, with error <= mu^6/R_1^2. The smooth D# is not symmetric; I checked that no step uses symmetry.

## (d) (T4), the cut-off phi and the weight 1/phi(q) — correct

With w = 1/phi(q#) = max(e^{-beta_n q#}, 1/A): the layers {w > level} of P-hat are in the list, so B:pair (an upper bound for every set) may be integrated over the level against w >= 0. This gives
sum of w H W <= sum of w + r_x. Since phi(Q1) >= phi(Q2)(1 - beta_n (Q2-Q1)^+), also for the cut-off function, w W >= 1 - beta_n (q# - Q)^+. So no factor A appears here. A enters only in B:last(d), as A*nu, and is counted there.
Then sum of H <= sum of w + ..., w <= e^{-beta q#} + mu/4, and the self-test 1_{P-hat} puts H# for H.

* The bound mu/4 + C/R holds for *each* x and only r_x is an average. This is needed: an average bound of mu/4 alone would not give (1-mu)n good vertices. The text does it this way.
* The set X in B:pair may depend on the level, so the positive parts are controlled. Correct.
* The choice of j (partner state later by up to 5/R) costs C/R on average over y, for each x. Correct, also for x*, where tau^{s^0} <= t_x/(nq).

## (e) Does Part I accept vertices as points of mass 1/n? — Yes

* Theorem A:main is stated for every finite Omega with positive masses. None of its proofs uses a lower bound for the masses or a bound for |Omega|. The formal statement (`formal/TriangleGame/Row/Defs.lean`,
  `RowTheorem`) also quantifies over an arbitrary finite type with arbitrary positive weights. I read that definition, I did not rebuild the formal proof; and its delta is only "some delta > 0", so the explicit
  delta in terms of zeta rests on the text.
* (R1): a block (K;i,j) has the length m_K D^{ij}(a,K), here at most C_0/n. Nothing needs blocks to be long.
* (R2): (T3) is used only at points K outside B_a, one at a time. The surplus sigma pays pointwise, because rho >= eta. The threats at the partner K need (T4) for the row K as an L^1 bound, which goes with D(a,.) <= C_0. No average over a.
* (R3): needs only (R1), (R2) for the partner's row, so no infinite regress. The pointwise inequality is forced by lowering G_t; the cost is the L^1 bound (T4) for the row K. I checked (B:ord): the total shift is 4/R <= 5/R.
* (R4): the same with (T4) for J and for *; the shift is 4/R in both directions.
* A smooth row may have D#(a,a) > 0, that is, a vertex as its own partner. Part I speaks about kinds and does not forbid k(t) = a. Harmless.

So there is no hidden average over classes. What replaces it is "good" (a statement about the row of a) and B_a (points left out of the row of a).

## (f) Toy experiments (`smooth_toy.py`, output `smooth_toy.log`)

One-row smoothing with moving self-tests, 3 x 3 cells, partners' rows either noise or a bipartite block structure.
1. An adversary chose the row by hill climbing and the order of the tests. The violation set moves by up to 0.92 of all points in one step, but the energy always drops by at least eps^2, and
   the number of steps was at most 134 (bound m/eps^2 = 4800). A moving violation set does not hurt.
2. Random 0/1 rows that satisfy (R2) on average: the violation set of the smooth row is empty or tiny, with and without self-tests. This says little.
3. A row built against the lemma (Walsh functions which the fixed tests see in H but not in D; the true row has e = 0 at every point): without self-tests the mass of the violation set is 0.22, 0.17, 0.13, 0.10, 0.04 for decreasing eps,
   with self-tests 0.11, 0.09, 0.05, 0.04, 0.03. Consistent with error/mu. The gap is only a factor of 1.5 to 2.7, so the toy does *not* prove that the self-tests are indispensable.

No counterexample found. The toy tests the smoothing only, not the game, not the calibration, and not the regime of the real constants.

## (g) Is n^{1/2-c} plausible? — Yes, no contradiction found

* To need q = (1+kappa) sqrt(2n), Maker has to gain about 2 kappa n pairs at a star (q^2/2 against n). A gain of n^{1/2} pairs moves q by O(1), a gain of n^{3/4} pairs moves it by n^{1/4}. The theorem allows a gain of n^{1-c}.
* The known lower bound sqrt(2n-2) - 3/2 is far inside. A future lower bound sqrt(2n) + n^{1/4} would only force c <= 1/4.
* The c of this proof is tiny. From the text's own conditions: theta = nu^{1/3} <= mu^6/R_1^2 gives K_4 >= 18K_1 + 6K_2 >= 24, and o(1) <= n^{-1/300} <= nu^2 at n = (2/kappa)^{K_0} gives K_0 >= 600K_4. So c = 1/K_0 <= 1/14400, and really smaller.
  So the claim is nowhere near the scale at which fluctuations of order n^{1/4} could matter. The calibration error for one row, n^{1-1/100}, is itself much larger than such fluctuations.
* I did not search for lower bounds in the literature beyond those cited in the text.

## SERIOUS

None.

## SMALL

1. **Line 183, must be corrected.** "Large means here and in all of Part II: ln n >= (2/kappa)^{K_0}". This is left over from the version with a power of ln n. The theorem (line 24), the constants (line 222) and the conclusion (line 631) use n >= (2/kappa)^{K_0}.
   Read literally, line 183 would restrict all of Part II to the range that gives only a power of ln n. I looked for a step that needs the stronger condition and found none: everything goes through (B:small), which follows from n >= (2/kappa)^{K_0}. So it is a wrong sentence, not a gap.
2. B:secrows: one sentence that a vertex may be its own partner in a smooth row (D#(a,a) > 0), and that this is allowed in Part I, would save the reader the question.
3. The paper gives no hint how small c is. A remark such as "the proof gives c below 10^{-4}" would be fair to the reader.

## Not checked

* The computer-assisted part of Part I (Proposition A:cert) and the table of multipliers.
* Part I beyond the question of (e): I read its proofs for the use of the masses, not for correctness.
* The absolute constants K, K_1, ..., K_0 were not computed; I only checked that each is chosen after those it depends on.
* Lemmas B:sets, B:load, B:fast and Theorem B:cal: read once and found in order, but not derived independently.
* Priority, citations and the introduction.
