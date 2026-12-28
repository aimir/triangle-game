# Referee report on s1.tex (pair rule, group model)

Labels: PROVED (re-derived by hand), CHECKED (by the own program with rigorous rounding), NUMERICAL, ERROR, GAP.

## Result in short
No ERROR and no GAP was found in the proof of the theorem. All lemmas were re-derived (PROVED).
Proposition "cert" and the box check of Lemma "axis" were verified again by an independent program with
interval arithmetic and another enclosure method (CHECKED). The attack found no violation of any statement (NUMERICAL).

## Task 1: reading (one line of reason for each step)

- Normalisation to beta=2: PROVED. With m'=lambda m, D'=D/lambda, lambda=2/beta: x, S unchanged, beta(1-S)dD = 2(1-S)dD',
  beta D^2 = 2(D'^2)'. The group O of mass zeta^2 has D=0, H=1, so it enters neither S nor D^2.
- Row identities (row1),(row2),(star): PROVED, also for the plays aa (dt=m_a dD_aa; the second forced half on H_aa goes into
  epsilon) and for k=b (row a and row b are both changed by the same play; each row has its own identity and nothing couples them).
  rho>0 for 0<t<1 by (H), so p=int dr/(2 rho) is meant for almost every t. H reaching 0 only ends plays of that pair; no
  step uses H>0.
- Lemma "rho": PROVED. Uses e(a,k)>=min(t,1-t) for every level of the partner.
- Lemma "dense": PROVED. int 2 rho dD_kj <= 1, layer-cake formula, eta strictly increasing below .085; nu<=rho1/lambda0 since eta(e)>=lambda0 e on [0,.2].
- Lemma "pay": PROVED. D^T(s)<=D(t) for s<t, theta<=2L x<=1/rho1, concavity gives exactly kappa=rho1(1-e^{-1/rho1}); factor 1/4 correct.
- Lemma "coup": PROVED (D does not decrease, H<=exp(-2D^2)); also for b=a.
- Lemma "axis": PROVED by hand up to the explicit function (each of the inequalities before and after "Together", the choice of
  two different rho1, monotonicity in e, the two pieces of (d,b)); e^{-1/rho1}<1e-4 holds for rho1<=.085. The pair a=b never has e<=1/256.
  The function itself: CHECKED, > .391 (needed .36).
- Lemma "both": PROVED.
- Lemma "dual": PROVED. Signs of all six kinds of terms are right. For "class of the partner" only the final value g_k (f_c) is used, any
  choice at a border is allowed, and class m-1 has gamma=0, so g_k=0 is harmless. The sum over j contains O (M_O=0<=y0) and a,b themselves.
- Lemma "ext": PROVED. Points looked at closely:
  - other closings to the end: H becomes larger before the end, f stays the same, so c^i grows, nothing else changes;
  - corners: on each interval between knots of eta(min(t,1-t)) the set {0<=A<=t, eta<=rho<=1-A} is the convex hull of its two end sections,
    whose upper vertices lie on the segments from (0,0,1) to (x_a,0,1) and to (x_a,x_a,1-x_a). At t=1/2 there is no knot (eta constant on [.2,.8]);
  - rho=0 corners: they give p but no closing; (rec) at both borders is enough because T_i is convex on the class; p enters elsewhere
    only through -gamma' p u' <= 0, so dropping it is allowed;
  - "one closing": for fixed f the pairs (dR,epsilon) have fixed total weight, M is affine, so one atom is enough; then M is convex in B on the
    part of B that belongs to one class. Both classes of a border must be in the list, and they are;
  - q=0: f does not enter, M is affine in B, so f=0; if after the second reduction q becomes 0, the first one can be repeated, and list (0),(1),(2) is complete;
  - hits after the closing: phi(y)/y is nondecreasing because h_i>=0; U and pen grow with z; so z=f is best.
- Proposition "cert": PROVED given the computation. Skipping rules: S<=x_a+x_b, Lemma "both", e<=1/256; the corner point (x,x) of a skipped
  square b1=a2 belongs to the closed diagonal square next to it. Item 2: eta(e)=max(eta(x_b),eta(1-x_a)) for x_a>=x_b, so the two sums are enough.
  The flag a-bar=1 only enlarges the set of plays. Tail: correct, and not needed in the own program (it works on U,V in [0,infinity)).
- Proof of the theorem: PROVED. (H) is a closed condition, finitely many pairs, S and e continuous, strict inequality at T_0.
- Zero masses: the text assumes m_k>0. The bound does not depend on the masses, so it passes to every limit in which S and x converge. That the
  process itself depends continuously on the masses is not used and was not checked.
- Remark with s1cert_z04.txt (second certificate, z=.04) and the corner done by hand there: NOT CHECKED (it is not used in the theorem).

## Task 2: own verifier (verify.cpp, output verify_output.txt)
Written from the text before s1all.cpp was read (only the token order of the certificate file and the order of the four children were taken from it).

Method. Coordinates P=e^{-U}, Q=e^{-V} in [0,1]. G_a(q;-ln P) is concave in P and convex in q, and p,q are affine in P,Q. So on a rectangle F is
at most the bilinear function through (tangent in P at the centre) x (chord in q); its largest corner value is a bound with quadratic error.
Rounding: every elementary result is widened by 4.5e-16 relative (4 half-ulps), exp and log by 1e-15 relative (NUMERICAL: against 113-bit
arithmetic the largest error of exp and log in 2e7 random arguments was 1.2e-16). The breakpoints of the envelope are computed in floating point, but the
integral over each piece is corrected by a rigorous bound for the difference between the maximum and the line used.

- CHECKED: ALL VERIFIED. 99 leaves, 3.8 million rectangles (the old program: 47 million), 11 seconds. Same result with other compiler options.
- CHECKED: signs, borders, rho1 in (0,.085], eta of the file = eta of the text; condition (rec) <= -9.8e-5 everywhere.
- CHECKED: leaves and skipped squares have total area 1; skipped: 7 by x_b>=x_a, 1 by e<=1/256, 2 by S<=x_a+x_b, 3 by Lemma "both".
- Margin y0-sup(F) per square (column "margin"; sup is exact to 2e-6): smallest 1.0e-5 in [.99609,1]x[.00781,.01172]; next .00027, .00035,
  .00038, .00039, .00044; 32 squares below .002; 95 below .01; largest .0139. This agrees with the control experiment of the text (6, 32, 95).
  The margin 1.0e-5 is 30 times the rounding allowance of the old program (3e-7); the widening of the intervals here is far below 1e-9.
- Lemma "axis": CHECKED > .391 with 9162 boxes.
- Controls, wrong certificates: six times one number of the file was changed by 2%. Four were rejected (true failures: the value exceeds y0 at a
  point); two changes left a valid certificate, with margins .0019 and .0109.
- Controls, formula (testF.cpp, testF_output.txt): in each of the 99 squares the history at the largest value found was written out step by step and
  M_j computed from its definition: it equals F up to 2.4e-10, so the supremum in Lemma "ext" is attained and y0-sup is known from both sides.
- Controls, other histories (testM.cpp, testM_output.txt): 1.8e9 random and hill-climbed histories of one vertex, M_j from the definition: never above
  the supremum of verify.cpp; the best history found is below it by 4e-7 (best square) to .0027 (worst), median 2e-4 (NUMERICAL).

## Task 3: attack (attack.cpp, output attack_output.txt), all NUMERICAL
Simulation of the normalised model (second order in the step; steps .05 in the search, .01 and .002 for the checks), up to 22 groups, hill climbing over
masses and moves from structured starts (near-complete stars, tiny vertices played against their centres, geometric leaf groups each closed completely, opposite orders).
On every refined plan all of these were tested at the final time for all pairs: (row1), rho_t>=eta(min(t,1-t)), Lemma "dense" and both parts of Lemma "pay"
for seven values of rho1, Lemma "both", Lemma "dual" and M_j<=y0 with the multipliers of the certificate.

- Lemma "dense" with D_kj really above L: reached. Largest <(D_k-L)^+>/nu found: .127 (zeta=.0224, beta=2.001), .227 (zeta=.002), .237 (zeta=.0005), .007 (zeta=.07);
  for zeta=.156 (beta=2.05) no plan reached D>L=1/(2*.085).
  No violation; the lemma has a factor of about 4 to spare in these plans. (For a complete star with fine leaves the left side is rho1/2, that is
  .18 nu for small rho1; plays at small levels against centres of near-complete stars add the rest.)
- Lemma "pay", first part, with u^N>0: largest <u^N>/(2 nu x_a) found: .127 (zeta=.0224), .227 (zeta=.002). Second part: slack never negative.
- Lemma "dual": slack never negative (down to 1e-5 near x_a=1); M_j-y0 always negative, at every step size used. With the state of each step recorded at its
  middle there are no violations at all; recorded at the start of the step there are small ones that vanish with the step.
- Smallest (1-S)/eta(e) found: 1.905, at beta=2.001 (zeta=.0224), pair with x_a=.900, x_b=.005: a star at the knot e=.1 of eta plus a very short second row.
  The text reports 1.96; the star alone gives 2. By zeta: 1.905 (.0224), 1.925 (.05), 2.000 (.1), 2.173 (.156), 3.529 (.3).
  With both levels >=.05: 2.31 (zeta=.0224); with both levels >=.2: 2.62.
- Range of Lemma "axis" (e<=1/256, x_b>=.64(1-x_a), zeta=.0005): smallest ratio 3.06, that is (1-S)/e about 1.1 (proved: .391).
The search is a heuristic one and proves nothing; it shows no plan near the bound eta.

## What remains untrusted or was not checked
- The rigour of verify.cpp rests on IEEE double arithmetic, on the compiler, and on exp/log being accurate to 1e-15 relative (tested, not proved).
- The second certificate (s1cert_z04.txt) and the last remark of the text were not checked.
- Nothing was checked about the finite board or about the other half of the planned proof; pair.tex was read only for the definition of the model.
- The step from positive masses to zero masses (see Task 1) is only a remark.

## Suggestions (no errors)
1. The certificate of the square [.99609,1]x[.00781,.01172] has a margin of only 1.0e-5; it is enough, but a new certificate for this square would make the check more robust.
2. The own enclosure (concave in e^{-U}, convex in q) removes the tail and needs 12 times fewer rectangles; it could replace the program of the text, with interval arithmetic.
3. In the numbers section: smallest ratio 1.905 instead of 1.96, and Lemma "dense" has now been tested with D_kj>L.

