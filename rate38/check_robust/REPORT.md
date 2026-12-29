# Check of `robust.tex` (and `ROBUST_NOTES.md`)

Numbering as in the compiled file: Theorem 1 (corner), Proposition 2 (tests imply inequalities), Lemma 3 (Fact 3 on the board), Definition 4,
Theorem 5 and Corollary 6 (middle region, side result), Lemma 7, Proposition 8, Propositions 9, 10, Corollary 11. [P] = `polyrate/sqrt2_poly.tex`; its Part I and its table are taken as given.

## Verdict

| statement | verdict |
|---|---|
| Theorem 1 (i)-(iv), corner, from (H1)-(H6) | **correct**. Proof checked line by line, and proved a second time by branch and bound |
| (H1), (H1'), (H2), (H3), (H5), (H6) from (T1)-(T5) | **correct** |
| (H4) from (T6)-(T8), that is Lemma 3, and so the sentence after Proposition 2 | **not proved, and Lemma 3 is false as stated** (finding S1). Cheap repair: cut off the weights E_i |
| Theorem 5, Lemma 7, Proposition 8 (middle region, constant L1 errors) | **correct**, given [P] |
| Corollary 6, delta = min(1e-5, zeta/60) | **correct**, can be used now; even zeta/50 with a one-word change in [P] (see below) |
| lemma of `exact/discrepancy.tex` | **correct** (one sentence in the wrong order) |
| Proposition 9 (debts <= 32 sqrt(q n ln 4n)) | **correct** |
| Proposition 10, Corollary 11 (forced debt) | **correct as conditional statements**; the notes say a little more than is proved (finding 3) |
| heuristic parts of Section 4 | orders of magnitude recomputed, they agree; not proofs |

## SERIOUS

### S1. Lemma 3: the bound E_i(j) <= 1/(s(1-s)) is not justified, and the lemma is false with this E_i
E_i(j) = q/(2f), where f is the number of free claims *in the turn in which k_i j was claimed*. The proof says: "By the induction hypothesis the turn had at least q h(s) free claims", s = level of k = k_i.
The hypothesis gives f >= q h only for the levels of the two ends of the edge that *Maker played in this turn*. A free claim kj may be made in a turn in which k is not played:
the rule of Theorem B:cal, which Proposition 9 also uses, takes the f_t cheapest pairs of the whole board. So f has nothing to do with s, and (5) fails.
([P] does not have this problem. In Part I the free claims of a row belong to its own plays. In Part II, Lemma B:bulk uses 1-S_T(x,y) of the claimed pair itself, not of the played one.)

*Counterexample to Lemma 3 and to (H4).* n = q^2/2, M large, delta < 1. Maker plays K = tau q partners k_i of a into a small set G, each delta q times.
After every such play he plays one turn at another vertex z of level between 1-1/M and 1-1/(2M), with a fresh partner. There 1-S = 1-level >= h, so the hypothesis holds, and f is between q/(2M) and q/M.
Breaker puts all f free claims of this turn on pairs k_i j, j in G. Their weight at k_i is exactly 1/q. Then a is played, first with k_1,...,k_K, then with fresh vertices.
- (T6) holds with equality. (T7) holds: weight sigma up to level sigma. (T8) holds: all pairs k_i k_i' are closed.
- The mass of G is only 2 delta/M, and Delta is about tau^2. So the left side of Lemma 3 is 2 tau delta, the right side is tau sqrt(56 delta/M). The quotient is of order sqrt(delta M), so it is unbounded.
- With q = 1e13, M = 1e4, delta = 1/4: Lemma 3 is wrong by a factor 13, and (H4) for a vertex b with C(b) = G, y = 2.5e-5, by a factor 10 with e4 and e4' at full size (`pay_counterexample.py`).
- The final conclusion is lost, too: there are values of w, y, Delta and of the averages that agree with (T1)-(T8) and have 1-S-h(y) = -0.09 y with area error w^2/4, and +0.004 y with area error 0.
  (These are numbers for the averages. I did not write down the whole position with b.)

*Repair.* Define E_i(j) = min( q/(2f), 1/(s(1-s)) ), that is q/(2 max(f, q h(s))), with s = level of k_i just before the turn in which k_i j was claimed.
- Then E_i(j) <= 1/(s(1-s)) by definition, and the rest of the proof of Lemma 3 is correct word for word (all other steps and the constants 28 and 21000 are checked).
- In a turn in which k_i itself is played, f >= q h(s), so the cut is not active. So "every play at k_i should contribute 1/q" stays true, and a calibrated Breaker satisfies the tests as before.
- (T7) and (T8) become weaker. (T6) becomes formally stronger, but it is the same kind of calibration test.
- "Weights 1/f" in Section 2.3 and in the notes must be changed. (H4) is used in cases (ii), (iii), (iv), so without the repair only case (i) of the board version is proved.

## SMALL

1. **(T4), relative error.** Section 2.3 says that a relative error 1e-3 is allowed in (T4) "because the size is 2y". That is up to 2e-3 y, but (2) allows e5 <= 1e-3 y, and the sum of the errors in the proof (.00998 y of .01 y) has no room.
   Repair: relative error 4e-4, or replace e5 <= 1e-3 y by e5 <= 3e-3 y in (2). Theorem 1 stays true with it (second run in `corner_bnb.log`), but the .01 y in the proof becomes .011 y.
2. **(T1') and the notes.** (T1') has the term -zeta^2: it asks for |O(a)| <= (w^2 + e_area - zeta^2) q^2/2. Section 4.2 and the notes say "at most about (5/4) w^2 n open pairs". For w near w0, where w^2 is about zeta^2, this is not the same.
   Repair that helps: b never plays at o, so (T5) gives more than (H6), namely <f> - zeta^2 >= (1-kappa) int t(1-t) f(k'(t)) dt - e6. Then the area condition is only e_area + e6 <= w^2/4 + zeta^2.
   With it the sentence in the notes is right (up to e6). Moreover (T1) then holds for every w if all debts are at most Eq (up to e6). So in (9) E about D is enough, not 6D, and the computation "E >= 2D-O(1)" becomes "E >= 2D/3-O(1)". The orders n^(1/6), n^(1/4) do not change.
3. **Corollary 11 and "T1 is false for w < q^(-1/3)/200 (proved)".** What is proved: Maker can force debt(a) >= q sqrt(r)/200, and it stays while he plays only at a. So (T1) is false at each such level *that he reaches*.
   It is not proved that he reaches them: with enough waste (closed sets) all pairs at a may be closed earlier. Also (T1) is needed only for open pairs ab with y >= w, and to raise y Maker has to play elsewhere.
   Section 4.2 says "without waste" and "for every vertex", which is right. The notes, the table in Section 4.4 and "E = O(1) or O(log n) is not possible with T1" should say the same.
4. **`exact/discrepancy.tex`.** "So Phi >= m - 3m/1000 all the time" uses that Phi does not fall apart from the retirements. This is shown only two paragraphs later, and there with this bound. It is a correct induction over the turns; say so.
5. **Section 5, table.** Recomputed (`corner_table.py`): with (H1) .149, .068, .008, -.080; with (H1') .196, .121, .066, -.011. So .136 for c = 0 is not reproduced (.149), the others agree up to the grid; "0.070" should be "0.068".
   The programs for this table and for the games between groups are not in the folder `sim`. I could not check the third item of Section 5.
6. **Size of (T5).** "w^2 n to y^2 n" should be "at most about (5/4) w^2 n", since F(b) meets O(a) only inside O(a). Otherwise "constant relative error" would be wrong. In Section 4.1, for y much larger than w, (T5) needs w^2 q >= C, not only yq >= C. The result w0 = n^(-1/4) is the same.
7. **Reference.** The remark after Theorem 5 cites "the table of Section 9" of [P] with its (T3), (T4). It is Section 13 there.
8. State in Sections 1 and 2 that w >= 0 (levels at most 1) and that all errors are >= 0.

## What was checked, and how

**Theorem 1.** Each case was derived again from (H1)-(H6) and compared with the text. The quantifiers are right: every w, y in the two ranges, and (i)-(iv) cover them. All constants: `constants.py` (interval or exact arithmetic).
`corner_bnb.cpp` proves cases (ii)-(iv) from (H1)-(H6) with outward rounding and without the case analysis of the text. It also gives 0.06 max(w,y) in place of max(w,y)/60. The true smallest value is about 0.068.

**Proposition 2.** With masses 2/q^2 and zeta^2 = 1-2n/q^2 the normalisation is right for every q^2 >= 2n (so for q >= sqrt(2n)+E): <p> = x, S = threats/q, and
<f> = w^2 - Delta + (2/q^2)(debt - 1 - m), Delta = (2/q^2)(waste) + x/q. debt <= debt_free is right: hits at a from plays elsewhere only lower debt(a).
The directions of (T1)-(T8) are right. Threats, free claims, other claims, "closed by a play at a" agree with Sections 6 to 9 of [P], except for the use of f in S1. (H1), (H5) need the count with all claims; (H2) needs the free claims and the hits by plays at a, as in the text.

**Theorem 5.** Lemma 7(a)-(e) and the remark on (R4_e) are right. Proposition 8: Step 1 costs (6), the change from f' to f'/(1+eta_b) costs (7), dividing the row by 1+eta_a costs (8). All relations that [P] uses hold for the hats: hat-epsilon >= 0, U <= u, V <= v, r+f+epsilon = e^(-U), bracket nondecreasing in g.
Both types are at most K-alpha for all 38 rows. The largest coefficients are 24.50, 76.78, 78.00 (text: 24.6, 76.9, 78.1). The error in the middle is < 3.4e-6, so the gain 6e-6 is right. In the corner the sizes (2) follow from e <= 1e-14 w^2, ebar <= 1e-8 w.
The programs of `paper/check/second` were run again on copies: 76 of 76 cases proved, 1471 squares, none left.

**Side result.** Corollary 6 is right and does not depend on Section 2, so not on S1. For exact rows (H1)-(H6) hold with all errors 0 and kappa = 0, and max(w,y) >= w >= zeta. The new delta is never smaller than the old one.
Every use of delta in Part II of [P] is a lower bound for delta or its definition; delta <= zeta^2/2 is used nowhere.
There is a shorter way without Theorem 1: in Lemma A:cor of [P] replace the case "y <= w/2" by "y <= w/4" and start the second case at w/4. For y <= w/4 the gain is at least 3w/4 - w/2 = w/4.
For w/4 <= y <= w the old computation is valid without change and gives .1 w. For y >= w it is >= .02 y as before. So the lemma holds with the gain w/50 in place of min(w^2/2, w/50), and Theorem A:main with **delta = min(1e-5, zeta/50)**.
For zeta = 0 the statement with 1e-5 (1-max(x,y)) is right, too; the proof of Proposition A:cert(a) does not use zeta > 0.

**Section 4.** Proposition 9: (B:one) holds for every c <= 1/40 and one type; both terms are sqrt(46 q n ln 4n), and 2 sqrt(46)/.425 = 31.92 <= 32.
Proposition 10: r >= 1 and the set X fits into the board for q >= 1e8, n >= q^2/4; the loss (1000r)^2/2 is at most half of the debt; the debt cannot fall, because the answers at k_i do not contain a.
Discrepancy lemma: the linear terms cancel, also for claims with an end that is not active; growth per turn >= lambda^2/9; the final contradiction 1.05m > 1.02m is right.

## Files
`constants.py/.log`, `corner_bnb.cpp/.log`, `corner_table.py/.log`, `scaling_check.py/.log`, `pay_counterexample.py/.log`. Run them inside this folder; `g++ -O2 corner_bnb.cpp`.
