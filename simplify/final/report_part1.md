# Referee report on Part I and Appendix A ("Adding up the four facts")

Scope: Sections 2-5, Appendix A, Table 1. Not covered: Part II, the citations, and the author's own program (`check.cpp` was neither searched for nor read, so nothing is said here about whether that program is correct).

## 1. Verdict

**Part I is correct.** I re-derived every lemma from (R1)-(R4), compared it line by line with the printed proof, and found no wrong inequality and no wrong constant. An independently written program proves the numerical part of Proposition 8(a) for all 19 lines and all four type combinations, and the covering in 8(b), with outward rounding. There are no serious errors. There is one wrong word (`share`, item E1), one step whose justification is not literally the one needed (E2, one-line repair), and some missing half-sentences (E3-E6).

| Statement | Verdict | Remarks |
|---|---|---|
| Fact 1 (area) | correct | needs only (R1), (R2), G<=1; so it also applies to the partner's row, as used in Lemma 4 |
| Lemma 3 ("few") | correct | t(1-t)=(1-x)t+t(x-t); minima I^2/2 and xI^2/4-I^3/12>=xI^2/6 (I<=x); sum 1/2(1-2x/3); >=1/6 since x<=1 |
| Lemma 4 ("hits") | correct | |
| Lemma 5 ("pay") | correct | see below |
| Lemma 6 ("coup") | correct | also for g(k(t))=0 |
| Lemma 7 ("cor") | correct | all three cases and all numbers; two comparisons are not written out (E3) |
| Theorem 2 from Lemma 7 + Prop. 8 | correct | delta=min(1e-5, zeta^2/2, zeta/50) depends only on zeta |
| Normalisation | correct | rho_t is kept fixed; afterwards max(1-A-C,h) is still rho_t, so (R2) holds in full |
| Step 1 | correct | all signs, 1-N=g+gamma L(g), derivative of Phi, coefficient -2 sigma of d_t |
| Step 2 | correct | both cases rho<=1-t and rho>1-t |
| Step 3 | correct | U<=u, V<=v, c'=e^{-V}-e^{-U}, r+f+eps=e^{-U}; for f -> f+eps see E2 |
| Step 4 | correct | type A, type B formula, separate linearity, one type per row |
| Step 5, convexity of Phi | correct | Phi''=2 sigma+2 omega-(K-alpha)(1-2x)>=2 sigma-(K-alpha)>=0 |
| Prop. 8(a), 8(b), numerical part | proved by my own program | Section 2 |

Details that I checked with special care:

- *Lemma 5(ii).* The kept plays have weight s(1-s)<=2rho_s, so their weighted density is <=r<=1 and Cauchy-Schwarz gives hat E^2<=hat e pointwise. If sigma plays lie before (after) the play, then s>=sigma (1-s>=sigma), so s lies in [sigma,1-sigma]. The bound 2ln(5(1-m/10)/(1-m/2)) increases in m and equals 2ln9 at m=1. The case m=0 is trivial.
- *Lemma 5(iii).* e^{-2V}=9^{-4}; 25/(8 kappa)=27.4695<28. From sets to functions: Jensen for the square root. The consequence is (X-14z|G|)^2>=0, and zu>7z^2 exactly on G. The trimming fraction 1/10 is practically optimal (the best possible is 27.468).
- *The constant 28 is not wasteful.* If E_t has level 1 on a set of mass 1/6 for all t, then <u,phi>^2/(<phi>Delta)=24. So no argument that uses only the properties used here gives a constant below 24.
- *Random partners.* All steps work if (R3) is read for independent choices of k(s) and k(t). The text does not say this (W4).
- *Lemma 7, numbers.* R<=1.46745 for y<=1/100 and R<=4.1952 for y<=9/10. The gains are 0.0275y (printed .02y), 0.176y (printed .17y), and 0.6158w (printed .6w).
- *Small levels, zero denominators.* rho_t>=h(t)>0 for 0<t<1, so dt=dr/(2rho_t) is fine almost everywhere. In Step 4 h(t)->0 is harmless, because the numerator N-2alpha_1(1-g)+gamma_bV_b is >=0.

## 2. The program

Written from the text only (directory `code/`; run the programs inside it, e.g. `g++ -O2 bnb.cpp -o bnb && ./bnb 1 19`).

**Linear conditions** (`linear.py`, exact rational arithmetic): all of (cond) hold for all 38 rows; `table.txt` equals the printed table. gamma+2alpha_1=1 holds with equality in many lines, so a floating point test must allow for rounding. Also alpha_1>0 and l+omega z>0 in all rows (needed, see E5).

**sup M.** I used a reduction that the paper does not have, and it makes the check much smaller. Put kappa=K-alpha and Q=N(g)+gamma_bV_b.
- The best t of type A is explicit: max_t [kappa t/2 - Q/(2(1-t))] = kappa/2-sqrt(kappa Q) if Q<=kappa, and -Q/2 otherwise.
- For fixed f,g,V_a,V_b the terms with a=e^{-U} are concave in a, and a lies in [f,e^{-V}]. So the best U is explicit, too.
- What remains is a function of **four** variables f,g,V_a,V_b.

`bnb.cpp` does a branch and bound on this 4-cube (interval arithmetic with outward rounding, monotone bounds and a mean value bound). **All 19 x 4 cases are proved, with 1,101 to 252,787 boxes each and a few seconds in total.** It assumes IEEE arithmetic and a library log/exp with error below about 2 ulp.

Controls:
- `bnb_test.cpp` compared the box bounds with 15.9 million values of the literal formula (M) on random boxes: no violation.
- With y0 lowered below the numerical maximum the program fails, at the maximiser (lines 1 and 16).
- With y0 lowered to just above the numerical maximum it still succeeds (lines 1, 3, 13, 16, 18, 19).

Non-rigorous maximisation (`supsearch.cpp`: 150 random starts with local ascent for each type combination, for the literal 8-variable formula and for the reduced one, plus a grid that includes all edges). Largest M-y0 per line:

| line | max M - y0 | types | | line | max M - y0 | types |
|---|---|---|---|---|---|---|
| 1 | -3.000e-4 | B,A | | 11 | -3.096e-4 | A,A |
| 2 | -3.012e-4 | A,A | | 12 | -3.011e-4 | A,A |
| 3 | -3.091e-4 | A,A | | 13 | -3.041e-4 | A,A |
| 4 | -3.052e-4 | A,B | | 14 | -3.099e-4 | A,A |
| 5 | -3.024e-4 | A,A | | 15 | -3.061e-4 | A,A |
| 6 | -3.035e-4 | A,A | | 16 | -5.607e-5 | A,A |
| 7 | -3.010e-4 | A,A | | 17 | -5.686e-5 | A,A |
| 8 | -3.015e-4 | A,A | | 18 | -1.909e-5 | A,A |
| 9 | -3.069e-4 | A,A | | 19 | -1.726e-5 | A,A |
| 10 | -3.036e-4 | A,A | | | | |

(Types: first letter row a, second row b. Where two combinations tie, one is listed.) The two forms agree to all printed digits, except in lines 18 and 19, where the ascent for the 8-variable form stopped slightly lower.

**Covering** (`cover.cpp`, rigorous): with margin 1e-5 the triangle 0<=y<=x<=1 is covered by 1330 squares, none left over. All 19 lines, both simple bounds and Lemma 7 are used. It also succeeds with margin 5e-4 (1996 squares). The smallest margin on a 1000 x 1000 grid is 6.06e-4, at x=.999, y=.01. So 10^{-5} in 8(b) could be replaced by 5*10^{-4}.

## 3. Attempts to break the statements

**Group plays** (`sim.cpp`): 3-6 groups with masses down to about 1e-13 (single vertices), pair rule with beta=2, with and without an unplayed group; 1000 random plans of Maker and about 10^5 steps of adversarial local search per statement.

**Abstract rows** (`absrows.cpp`, `absmid.cpp`): pairs of rows built directly from (R1)-(R4) that do not come from a game. The partner states are chosen adversarially from the larger class that the proofs really use, and f,g are cut by (R4). This reaches the regime rho_t=h(t), which group plays never reach (up to 23% of the plays of a row in the random samples). About 10^6 adversarial steps per statement.

| Statement | group plays | abstract rows |
|---|---|---|
| Fact 1 | slack >= -5e-7 (discretisation) | not tested separately |
| Lemma 3, quotient left/right | >= 6.0 | >= 4.0 |
| Lemma 4, slack | >= 0 (0 at level 0) | >= 0 |
| Lemma 5, 28<phi>Delta/<u,phi>^2 | >= 6.06 | >= 1.167 = 28/24 |
| Lemma 5, consequence | >= 0 | >= -1e-14 |
| Lemma 6, slack | >= -2e-6 (coarse step), -8e-9 (fine step) | >= -1e-15 |
| closing by common neighbours, (R3)/(R4) | >= -9e-7 | imposed |
| 8(a), smallest slack over all lines | >= 1.3e-4 | >= 1.5e-4 |
| Theorem 2, 1-S-max h | > 0; quotient by min(w,1/8) >= .4998 | > 0 |
| Theorem 2, strip .3<=x<=.95, y>=.05 | - | >= .066 |

No counterexample. A first run of the abstract search with the coarse step .02 (and with a mistake in my test program for rows that reach level 1, corrected afterwards) gave slacks down to -4e-3 for 8(a) and -2e-3 for Theorem 2. The same plans have positive slack with the steps .004 and .001, and the corrected search with step .005 found no negative slack. The smallest true slacks occur near the star (x->1), as expected. In the middle strip the theorem seems to have much room.

`steps.py` checks the pointwise claims (Step 2, Step 4 over all rho in [h(t),1], monotonicity in g, closed form for the best t, convexity) and the numbers of Lemmas 5 and 7 on random points: no violation.

## 4. Errors

Serious: none.

Small:

- **E1 (Section 3, after the definition of d_t).** "This is the share of the Maker neighbours of a whose pair with the new partner is closed already" is wrong: d_t is their *number divided by q*, not their share (the share is d_t/t). Replace by: "Divided by q, this is the number of Maker neighbours of a whose pair with the new partner is closed already."
- **E2 (Step 3, f -> f+eps).** The text says that this makes the sum larger "as Step 4 shows". Step 4 shows monotonicity only for the two formulas A and B, but in Step 3 the integrand is still T(t,rho_t) with general (t,rho). Repair, to be put in Step 3: "The bracket in T is nondecreasing in g for all t and rho: its derivative is 1-gamma(1+ln g)-2alpha_1(1-t-rho)^+ >= 1-gamma-2alpha_1 >= 0." Then the sentence "Both formulas for T are nondecreasing ... This was used in Step 3" can be deleted.
- **E3 (Lemma 7, cases 1 and 2).** The comparison with the maximum is missing. Case 1, add: "and h(y)<=h(x), since y<=w<=1/2 and h(x)=h(w)". (In the second range of the lemma this case occurs only for w=y=0.) Case 2, add: "while h(x),h(y)<=w/2, so the gain is at least w/10". In case 3 "In both cases" should be "In both ranges".
- **E4 (Step 5, t->1).** The variables are said to lie "all in [0,1]", but M has the factor 1/(1-t) and is not defined at t=1. Either say how the program treats this edge, or remove t by the formula of Section 2.
- **E5 (Step 5, e^{-U}=0 and alpha_1).** The formula for V divides by alpha_1, and at e^{-U}=0 one needs M=-infinity. Add to (cond): "alpha_1>0 and l+omega z>0".
- **E6 (Proposition 8(b)).** The sentence can be read as if the assumption of Lemma 7 "gives" the inequality with 10^{-5}, which is false for small w. Replace by: "For every pair x>=y in [0,1] the assumption of Lemma 7 holds, or one of the bounds S<=x+y, S<=sqrt6(2-x-y), S<=y_0+Phi_a(x)+Phi_b(y) (for some line) is at most 1-max(h(x),h(y))-10^{-5}."

## 5. Where a reader will stumble

- **W1. The letter q** is the bias and also the function D_b^y, both in Section 2 ("divided by q", "qS_ab threats", then "q=D_b^y"). Lemma 6 and the appendix then have "gamma q V". Rename the function (for example p_a, p_b for the two densities and f_a, f_b for the open shares; this also makes "the same with a and b exchanged" easier).
- **W2. Other letters used twice.** V: the constant 2ln9 in Lemma 5 and a variable in the appendix. sigma: a number of plays in Lemma 5 and alpha-omega-l/sqrt6 in the appendix. U and u, c and c', T (type formula) next to t.
- **W3. The rates in "The picture" are not derived**, and the unit is missing. Proposed text: "Let x_a grow by dx. Then every vertex of the group of a gets q dx new Maker edges to the group k. For each of them Breaker has q(1-S_ak) free claims, so the vertex loses q^2(1-S_ak)dx pairs to the group k; divided by n this is beta(1-S_ak)dx. In the same way a play with a vertex of the group k closes the open pairs to its qD_k neighbours, and the open share H_a(j) decreases at the rate beta D_k(j)H_a(j). For beta=2 ..." For the dummy group add: "Give the real vertices the total mass 2/beta. Then the densities D are multiplied by beta/2, and beta becomes 2."
- **W4. Random partners.** "Nothing changes below" is too short. Proposed text: "The partner may be random: for every t there is a probability distribution for (k(t),E_t,G_t). Then A_t, C_t, rho_t are random, too, the choices for different t are independent, (R3) and (R4) hold almost surely, and integrals over t include the mean over the choice. The functions D_a^t and H_a^t are not random."
- **W5. Undefined: "last state".** Say: "the last state of a row of level x is the pair (D^x,H^x)". Say also that E_t, G_t are the D and H of the partner at this time, that <E_t> is the level of the partner, and that 0<=G_t<=1. "nondecreasing and nonincreasing in t" needs "respectively".
- **W6. (R2) is an inequality; why?** Add: "We write <=, because pairs may also be closed by plays at the other end." The sentence "So (R2) contains the hypothesis ..." should mention the maximum: "By the maximum in rho_t, (R2) contains the hypothesis that in every earlier play Breaker had at least h(t)q free claims."
- **W7. Section 5, meaning of the seven numbers.** Only K, alpha, l occur in Phi. Add: "The numbers omega, alpha_1, gamma, z occur only in the proof of (a): omega, l, gamma are the multipliers of Lemmas 5, 4, 6, alpha is the multiplier of Fact 1, and z is the number z of Lemma 5."
- **W8. Section 5, S<=x+y** has no reason. Add "(since f,g<=1)".
- **W9. Section 4, first line.** "b is young" does not fit y<=9/10. Better: "a is nearly played out and b is not".
- **W10. Step 1.** "The integrand contains ..." should be "The integrand becomes ...", and recall 1-N(g)=g+gamma L(g).
- **W11. Step 3.** "Let q have the same meaning for b" is unclear. Better: "In the same way q(j) is the integral of dr/(2rho) over the free claims of the row b at j."
- **W12. Step 4.** "where the second formula is a definition" is puzzling. Better: "For type B the formula is not T(t,1/8) for some t; it is an upper bound, as we show now."
- **W13. Step 5.** "moved into the interval" should be "if this number lies outside [e^{-U},1], take the nearer endpoint". Give the reason: the terms with V are concave in V.
- **W14. Step 5, size of the computer part.** The four-variable form of Section 2 can be stated in five lines. The reader then sees an explicit function of four variables, there is no singular edge t=1, and the check takes seconds.
- **W15. Proposition 8, after (b).** "one explicit function of at most six variables for each line" should be "four explicit functions (one for each combination of types)".

Cross references in Part I and Appendix A are correct.
