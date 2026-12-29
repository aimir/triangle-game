# Referee report on `sqrt2_rate.tex` (quantitative version, Part II)

Line numbers `l.` are those of `sqrt2_rate.tex`. I redid each estimate by hand. Notation of the paper;
`N` stands for n^{1/100}, `x ~ k^a` means the power of kappa as kappa -> 0.
`changes.diff` was compared with a fresh diff of the two source files: it is complete.

Exact sizes used below: sigma = zeta^2 = kappa/(4+kappa), eta = zeta/8 for all kappa <= 1 (zeta <= 0.448),
C_0 = 1/(eta beta) <= 4 sqrt(5/kappa), 1/delta <= max(10^5, 10/kappa, 112/sqrt(kappa)), Lambda, T_1 ~ k^{-1/2},
ln C_1 = 2 beta C_0^2 <= 480/kappa. So C_1 is the only exponential constant in Part II.

## 1. Table

| Lines | Claim | My own bound | Verdict |
|---|---|---|---|
| 92, 132-153, 166 | delta = min(1e-5, zeta^2/2, zeta/50) | corner lemma: gain >= w^2/2, resp. 0.115w, 0.027w, 1.75w in its cases, w >= zeta; elsewhere 1e-5, no dependence on zeta. Own bisection of part (b) with the printed table: 2077 squares, no failure | CORRECT (S1: write the formula into the statement) |
| 173-176 | beta_n >= beta, sigma, zeta polynomial | beta_n - beta <= 4/sqrt n; formulas above | CORRECT |
| 185-186 | 1-S >= eta | h(1-zeta/2) >= 0.19 zeta >= zeta/8; S <= 1/2 for levels <= 1/4 | CORRECT |
| 205-209 | hierarchy, no circle | exponents K of C, C_R, C_M come from finitely many formulas and use no K_i. K_1 <- kappa only; K_2 <- K_1; K_3 <- K_1,K_2; K_4 <- K_2,K_3 (and C_1 <= M); K_5 <- K_1..K_4; K_0 <- all | CORRECT, tested with explicit constants (section 3) |
| 211-213 | (B:small), M, 1/nu, e^C, ln n below powers of N | needs (2/k)^{K'} + K(ln M + 2 ln 1/nu + ...) <= ln n/600; true for K_0 > K_5 + const | CORRECT |
| 224-245 | calibration theorem | coefficients rechecked: 18.4c-23c < 0, 18.4c-0.7 < 0 for c <= 1/40; nothing requires j_0 small; sum over j_0 types gives j_0^2 q ln(2/w), 23/j_0 A, 2 j_0 q V; variation of g_t in a type gives C_0/j_0 A | CORRECT for j_0 = N |
| 252 | bulk tests err <= C n^2/N | terms C n^{1.52} ln n, 24 n^2/N, 2 j_0 q V <= C (q^2/n) n^2/N | CORRECT |
| 254 | row tests err <= 24A/N + o(n) | n^{0.52} ln^3 n + n^{0.98}; with A <= 3n total C n^{0.99} | CORRECT |
| 266 | number of claims | 0.425 rho q + 7 < rho q/2 iff q > 94/kappa; step (6) rho q/8 | CORRECT |
| 271-276 | clock, strip bound | at most 3q closings per turn; jump per turn <= C n^{-1/2} | CORRECT |
| 279-281 | sets lemma (a),(c) | due <= n(1+48/j_0)+o(n); degree <= 1.1 C_0 q; level error C_0*72/N | CORRECT |
| 279-281 | sets lemma (b), N^3 | (4/eta) j_0^2 (abs X + abs Y + 4) ln n <= 12.3 ln n N^2 (abs X+abs Y)/eta <= N^3(...) as ln n/eta << N | CORRECT |
| 292 | cost of a service, Theta = N^6 | abs W (N^6-N^3-8/eta) <= N^3 abs P + 2 | CORRECT |
| 294-298 | cup game, l = n^{0.1} | max <= (5q/Gamma)(ln n+3) <= l; step (6) needs 336 ln n <= kappa N^3; one vertex <= 8q/N^3 + 11 q ln n/N^{10} + 1 | CORRECT |
| 300 | load lemma (b),(c) | 2l+q/N^2+1 <= 2q/N^2 since n^{0.1} << n^{0.48}; <= n/l services | CORRECT |
| 302-305 | fast partners | E <= 100 nu^{2/3} q/(kappa beta); needs nu^{1/3} <= kappa beta/400 and theta q >= 12 | CORRECT (S2: second condition not mentioned) |
| 308-314 | representation lemma | <= 50 C_0 n/N; parameters n^{Cn}, V <= 2n; no R, M | CORRECT |
| 324-335 | two balances | V <= 3n+4C_0 nq/N^2; errors <= 400 C_0^2 n^2/N and 700 C_0^3 n^2/N; one pair of sets, one cell; no R, M | CORRECT |
| 338 | W <= C_1 <= e^C | beta_n <= 2 beta; ln C_1 <= 480/kappa | CORRECT |
| 340-360 | weights proposition | second order C C_1 per turn, C C_1 n^{3/2} in total; test normalised by C_1, so V is free of C_1; multiplied back: C C_1 n^2/N. C_1 is written at each place | CORRECT |
| 364-365 | Frieze-Kannan | gain > eps^2 per step, <= m/eps^2 steps, factor 4 each | CORRECT |
| 375 | number of classes <= M | m = R_1^2+R_1; ln(count) <= R_1 ln(C_0/eps+1) + 2.8 R_1^2/eps^2 = (2/k)^{O(K_2+K_3)} | CORRECT |
| 378 | average of omega_y <= C nu | 12 beta_n nu + 12 q/n^2 | CORRECT |
| 379 | C_1 <= M | 480/kappa <= (2/kappa)^{K_4} for K_4 >= 9 | CORRECT |
| 380-386 | averages (a)-(c) | cut norm of D^{<=i}/C_0 at most R_1^2(eps+2C nu); (c) eps+6nu <= 1/R; needs C nu <= eps | CORRECT, C_R a power of R_1 |
| 392-400 | number of flagged vertices | (1+3 M R_1) C C_1 n/(N xi). (F1) carries no M; C_1 only in (F3) | CORRECT |
| 402 | time to kill them | <= 64 M R_1 C C_1/(kappa beta xi N) nq < nu nq/2 iff ln n >= 100(ln M + ln 1/xi + ln 1/nu + C) | CORRECT |
| 409 | last windows (a) | C_0 err/n <= C/N, for all y | CORRECT |
| 410, 424-426 | (b) error C theta | 2 theta(1+Lambda) beta_n + o(1); fast-partner lemma covers s^0..t^* | CORRECT |
| 411, 428 | (c) error o(1) | 2 Lambda beta_n/N^2 + C/N | CORRECT |
| 412, 430-432 | (d) | xi + 2 beta C_0^2 C_1 omega_y + C C_1/N; second order C C_1 q | CORRECT |
| 420 | number and movement of the row tests | <= (C_0/nu)n(n+4MR_1) <= n^4; V <= C + n^{0.46} | CORRECT |
| 439-441 | S in terms of rows | 4 C_0(1/R+3q/n); d(x,y) average C/N, no M | CORRECT |
| 443-448 | upper bound for S at x | xi + C_0 omega_y + 2/N^2 + C/N | CORRECT |
| 465-466, 475-479 | (T1), (T2) | (C_0+1)/R needs 3C_0 q/n <= 1/R; 1/R+1/(nq) | CORRECT |
| 481-483 | good classes | bad mass 2mu^2+mu^3; B_a mass <= mu; mu^4 suffices | CORRECT |
| 494 | (T3) classes, free claims | M^2 R_1 C/N; C/R once: 4 beta C_0^2/R; class averages: C C_0^2 R_1^4 eps | CORRECT |
| 496-498 | (T3) classes, hits | M^2 R_1 C/N + C C_0^2 R_1^4 eps | CORRECT |
| 502-506 | (T3) for * | M R_1(xi + C theta + C/N) + C(xi+nu) + C/R + C_R eps | CORRECT |
| 508-512 | (T4) | 36 beta^2 C_0^2/R from the time shift; C C_0^2 R_1^4 eps; M^2 R_1 C C_1/N; for * also M xi + C C_1 nu. The factor exp(beta Q) <= C_1 is divided out BEFORE the C/R and C_R eps errors are used, so C_1 does not multiply them | CORRECT; this was the most likely place for a hidden exponential |
| 519-520 | masses, levels | difference <= C_0 mu | CORRECT |
| 528-533 | threats changed by C mu | 2(C_0+1)/R + 7 C_0 mu; exponents beta' <= beta, no exp of C_0^2 occurs | CORRECT |
| 535-542 | (R2), C mu/eta <= sigma/2 | mu <~ k^{1/2+1/2+1} = k^2; also mu(1+sigma) <= sigma/2 | CORRECT |
| 544-546 | levels <= 1-zeta, (R3) | (1-t)^2 >= zeta^2 on an interval starting at 0 | CORRECT |
| 548-555 | (R4), C mu <= delta/8 | 8.5 C_0 mu + 3(C_0+1)/R <= delta/8, i.e. mu <~ k^{3/2} | CORRECT; the number of blocks (depends on M, R) does not enter |
| 560-563 | many bad pairs | delta rho q^2/320 >= delta rho n/160 | CORRECT |
| 565-567 | choice of y | 2 mu < delta rho/160, i.e. mu <~ k^2; mu + 2/q < delta/8 | CORRECT |
| 569-571 | final computation | (1+k)(1+k/4) <= 1+3k/2; 2 <= (k/2) sqrt(2n); rounding costs <= (ln n)^{-1/K_0} sqrt(2n) | CORRECT |
| 21, 24 | lower bound, small n | own star computation: Maker wins if (q+1)(q+2)/2 < n-1, which gives q* >= sqrt(2n-7/4)-3/2 | CORRECT |

## 2. Findings

SERIOUS: none.

SMALL (none of them affects the truth of the theorem):

* S1, l.92 and l.182. Part II uses "the number delta of Theorem 2" with a formula, but the theorem only says that some
  delta exists; the formula is in the last line of its proof. Repair: state delta = min(1e-5, zeta^2/2, zeta/50) in the theorem.
* S2, l.303. E+3 <= theta q/2 needs also theta q >= 12. Repair: add "and theta q >= 12 by (B:small)".
* S3, l.13. The correction is the FIRST factor of the product. Repair: "Up to the first factor".
* S4, l.120-122 and l.629 use kappa for two other numbers, while kappa is now the global parameter (since l.24).
  Repair: other letters there, or add kappa to the remark on letters in l.213.
* S5, l.48-52. The status section speaks about referee reports for the version without rate. Repair: say that Part II was
  changed afterwards and which checks refer to the new text; the folder `check` is not beside this file.

## 3. The constants with explicit numbers

`constants.py` contains my list of all requirements with explicit constants in place of C, C_R, C_M, o(1).
It is consistent: in the form (B:choice) of the text all requirements hold on the tested values of kappa (13 values, 1 to 1e-20) with
K_1=26, K_2=119, K_3=611, K_4=1471, K_5=1473, K_0=1481. (The numbers are large because absolute constants such as 10^5
and 2000 have to be written as powers of 2/kappa >= 2.)

If absolute factors are allowed (mu = a_1 k^{k_1}, 1/R = a_2 k^{k_2}, ..., ln n >= a_0 k^{-k_0}), which is harmless for a
theorem with an unspecified C, `exponent.py` gives, with the same factors for kappa from 1 down to 1e-400:

| | mu | 1/R | eps | ln M | ln 1/nu | ln n |
|---|---|---|---|---|---|---|
| proof as written (all table errors <= mu^4) | 2 | 9 | 47 | -113 | -113 | -113 |
| C/R errors compared directly with mu, thresholds mu^3, mu^2 for the averaged errors | 2 | 3 | 21 | -49 | -49 | -49 |

By hand: k_1 = 2 (from l.536 and l.567), k_2 = 4*2+1, R_1 ~ k^{-9.5}, k_3 = 8+1+4*9.5 = 47,
ln M ~ R_1^2/eps^2 = k^{-(19+94)}; nu, xi and n only need multiples of ln M.

**Exponent.** (B:choice) taken literally: c = 1/1500. The same proof with absolute factors: c = 1/113, so c = 1/200 is
admissible with a wide margin. With the small change in the second line of the table: c = 1/49.
Reliability: 1/200 good (hand computation and script agree, factor 1.7 of margin), but it depends on my list of requirements being
complete, and l.205-213 must be rewritten with absolute factors before it can be stated. 1/113 fair. 1/49 only plausible:
the changed paragraph on good classes is not written out anywhere. The factor a_0 is about 10^443, so the bound says something
only for ln n far above 10^443.

## 4. Verdict

Given the earlier paper (Part I with its computer step, and the structure of Part II), the theorem with the rate
q*(n) <= (1+C (ln n)^{-c}) sqrt(2n), c > 0 absolute, is proved. I found no hidden exponential, no error term that silently
depends on mu, R, eps, M, nu, xi, and no circular choice.

## 5. What I did not check

* The two rigorous programs of Part I. I only ran a floating-point local maximisation of M for all 19 lines and all type
  combinations (`part1_dual.py`; the values found stay at least 2.6e-4 below y_0) and my own floating-point bisection for
  part (b) (`part1_delta.py`).
* The hand proofs of Part I (Lemmas 3-6, appendix steps 1-4) beyond what is needed for the form of delta: read, not redone in detail.
* The quotations from the literature, except for my own derivation of the lower bound.
* The simulation of the calibration rule (`calib_sim.py`, partly run) is a weak test only; the verdict rests on the hand computation.
* The PDF was only compared with the source on its first page.
