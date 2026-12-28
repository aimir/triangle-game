# Referee report on board/board.tex, Sections 8 to 11

Labels: CORRECT / WRONG / GAP (repairable, with repair) / UNCLEAR.
Task: assume there is an error and find it. Sections 1 to 7 were read first and their lemmas taken as given;
every use of them was compared with the exact statement. No notes or design files were read.

## Result

No error was found that affects Sections 8 to 11. One step is false as printed but harmless (G1), and four places are
stated a little too loosely (G2 to G5). All five have repairs of one or two lines. This is not a proof that the
transfer theorem is right: it depends on Sections 2 to 7 and on (H_beta), which were not refereed here.

| place | verdict |
|---|---|
| Lemma compact | CORRECT |
| simple facts (i)-(iv) | (i)-(iii) CORRECT; (iv) GAP G2 (wording) |
| limit objects, Lemma limprop (a)(b)(c) | CORRECT ((b) uses G2) |
| Lemma eqbulk (E), (A), (B) | CORRECT (uses G2) |
| Lemma Sup | CORRECT |
| sigma-algebra T, measurability in T x T | CORRECT |
| Lemma eqmark, (m1) = (E*) | CORRECT |
| Lemma eqmark, (m2) = (A*) | CORRECT |
| Lemma eqmark, (m3) = (B*) | GAP G1 (one displayed inequality not justified at one index; the conclusion holds) |
| common path, (rowpath) | CORRECT |
| Lemma path, (QM) | CORRECT |
| Lemma lln | CORRECT |
| Proposition comp | CORRECT, wording G3 |
| Corollary Sstar | CORRECT |
| Section 10 | CORRECT, wording G4 |
| Section 11 | CORRECT, wording G5 |

## Gaps

**G1. Lemma eqmark, proof of (m3), display after "for each i, l", term l = 1.**
The factor D*_k([0,T_1] x [0,a_{l-1}]) is for l = 1 the mass of the line c' = 0. The text excludes charged lines only for
0 < i < N. The board quantity D*_{n,k}([0,T_1] x {0}) counts claims made in turn 0 only, so it tends weakly to 0. But the
limit measure D*_k may have positive mass on this line. Example: Maker first plays x* to a positive level. This takes
O(q) turns, the clocks of all other k stay o(1), and D*_k sits on c' = 0 for typical k. So the display does not follow for l = 1.
*Repair:* put 0 for this factor when l = 1. The lost part is at most C a_1, because D_{yk} has average mass at most
C_0 a_1 on 0 < c'' <= a_1. It disappears when the points a_i are refined, and (m3) is unchanged.

**G2. Fact (iv) is stated for G_n with values in C(K), but it is used for step functions of the clocks**
(tau^n, S_n, L_n, S*_n, L*_n jump in c, c'). *Repair:* ask for bounded Borel G_n with
int sup_K |G_n - G| -> 0 and G in L^1(C(K)). The proof is the same. The uses satisfy this by the strip bound and (equi).

**G3. Proposition comp, "the entries H^m_kl lose on average at most ... <= Ce".** (Qm) is stated for i != k only; the sum over l
also contains l = k. This term has weight mu_k <= 1/m and bounded change, or can be left out, since l = 0, i, k are left out
in the next display anyway.

**G4. Section 10, "for a fixed y every limit point lies in Gamma*_y".** The set Y* depends on n.
*Repair:* let d_n(y) be the distance of (c,c') to Gamma*_y for y in Y*_n and 0 otherwise; d_n -> 0 almost everywhere,
hence in measure.

**G5. Section 11, "at most C m^{3.25} plays".** The number is right (about m^{1.25} steps, m^2/2 pairs each), but a reader may fear
that errors add up over m^{1.25} steps. They do not: the sampling error is uniform in lambda, and in (Um) the error of
step h is multiplied by Delta_h, with sum Delta_h = D_ik <= C_0. One sentence would help.

## What was checked, by point

**1. Compactness.** Rows and columns get one common partition, so kernels need not be symmetric. Nested partitions of
bounded size for a <= i, then a diagonal subsequence, cover countably many kernels. Integrals of D_n need the factor 1/C_0.
Every passage to the limit was checked for products of two weakly convergent sequences:
- (E): u_n v_n phi (1-S_n) strong in L^1(C(K)), against D_n (cut norm). S_n is strong by (iii).
- (A), (B): L_n strong by (iii), against D_n.
- (m1): psi_n and S*_n strong, against D*_n (weak).
- (m2): D_n^{c''}(k,y) in cut norm against H*_n psi_n (weak) gives L*_n strong; then against D*_n (weak in k).
- (m3): weak in y, cut norm in (y,k), weak in k. This is allowed, since the limit kernel is a compact operator.
No product weak times weak at the same vertex occurs.

**2. Limit measures and jumps.** Existence, positivity and support follow as stated. The non-strict inequalities do not
matter by the strip bound. All clocks together grow by at most C/q per turn, so the clocks that move by a constant in
o(nq) turns belong to o(n) vertices, also if Maker plays a small set very fast. Hence, for fixed s, almost no y jumps
at s, and J_x is countable: two sampled vertices almost surely never jump together, and the same holds for x* and y_k.

**3. Clocks in (A), (B).** D^{c''}(k,y) is taken at the clock c'' of k and H^c(x,y) at the clock c of x, both in the turn in
which xk is claimed. The difference to the state at the start of the turn is at most 3q entries per row.

**4. Marked row.** Lemma bulk is not used for x* (it would be useless for one row); only "not flagged at s^0" and Lemma last are.
- x* is not flagged at s^0 = s_{w-1}, because it has an open pair at t* > s_w. Case w = 0 is fine.
- Lemma last is two-sided nowhere; (b), (c) are used in the direction in which they are stated, and only for psi_{p,z}
  formed at s^0 and cells of length 1/r_n. Errors: r_n^2 xi_n = 1/r_n and r_n eps'_n, both -> 0.
- The weights chi do not have to be known to Breaker, since the flag averages the negative parts over all z.
- psi times B_i(c_y(s^0)/T_1) is again in the class. Bernstein's argument gives all nonnegative T-measurable test functions.
- In every bracket exactly one factor at y is not T-measurable (D*_y, H*_y or P*_y). S*, M*_y and N*_y are T-measurable in y.
  In k the starred measures are integrated against T-measurable functions. So conditional expectations may be taken.
- Lemma Sup: for t <= s^0 the maximum over t <= s in the flag is used, for t >= s^0 Lemma last(a) with O_{s^0}(y), then omega_y.
  The errors have small averages, and the inequality has the right direction for 1 - S.

**5. Common path.** The set of common points is a chain; at each s at most one clock moves. For (QM) the integration by parts
needs no common atoms: a common atom would need one clock value c'' of z charged by both rows; for fixed z and one row these
values are countable and avoided by almost every other row. Points at which k jumps lie on countably many lines of row i,
which have measure 0. With i = 0 or k = 0 the same argument works; the strip bound for the second coordinate of row 0
(which is not available) is never needed.

**6. Comparison.** C_1 = C_3, and C_3 comes from the D^m only; C_2 depends on C_1 and is paid by the gain. So there is no circle.
Identity checked: beta'(1-S) - beta theta (1 - theta S) = beta theta (theta-1). Also checked:
- theta S(lambda_r) < 1 is obtained from the legal state after step r, before it is used in step r+1.
- Large atoms Delta_h are harmless, since S^m and Q^m stay within Ce of their values during the whole step.
- H^m > 0: from U^m >= max(kappa D, 1 - C_4 D), uniformly in the pair.
- Pairs ii are never played, but H_ii changes; the terms l = i, k and the group of mass m^-2 are of order 1/m and m^-2.
- The model in Section 1, in pairrule/pair.tex and in pairrule/s1.tex is the same. s1.tex gives a margin that depends only on beta,
  for all masses, all plans, all pairs, all times. Only this is used (for a != b).

**7. Section 10.** At step (4) of a turn t in [t_1, t*) with a play at x* the pair x*y* has value >= S_{t+1} >= 1 - 3eta/4 (t+1 > t_1).
It is not claimed, so ceil(rho q/20) others are. Their value at the start of the turn is lower by at most 1/q. They are distinct,
so |Y*| >= (eta q/8)(rho q/20), a positive density. Contradiction with S* <= (1-eta)/theta < 1 - 3eta/4 on almost all y: correct.

**8. Units and numerical tests** (small own programs, simplified Breaker with random free claims; tests only, no proof).
- Single star: E = beta(1-X)dX, so X <= 1 - sqrt(1-2/beta), the known value. Uniform Maker: h = 1 - beta D and final degree n/q, as on the board.
- Board n = 2000, beta = 2.965, uniform play to D = .12: open share .640 (limit .644), share closed by threats .0322 (limit .0326).
  Then all plays at one row: open share at X = .234 / .325 is .388 / .160 (limit .389 / .168); S is .192 / .227 (limit .196 / .228).
- Maker plays out the rows one after another, so that every vertex jumps; board n = 4000 against a plan of 40 groups:
  share closed by threats .0874 against .0877 at the end. Open share .285 against .266; a difference of up to .025 is expected,
  as the plan leaves out the diagonal.
- Proposition comp: a plan of 240 groups at theta^2 beta (beta = 2.2, theta = 1.15, jumping rows, marked row of mass 0), sampled rows,
  finite plan with theta D. No play was stopped by H^m = 0. min(H^m - H) = -.110, -.072, -.030, -.026 for m = 20, 80, 320, 640.
  A second random plan gave -.041 for m = 320. In a separate run with every group taken once (no sampling) it was 0. Only S up to .33 in the bulk was reached,
  so the critical range near S = 1/theta was not tested.

## Attacks that were tried

- *Partners prepared shortly before.* q partners can be prepared in about q^2 << delta_n nq turns, inside the last windows. Then they are
  w-fast, and Lemma fast allows only 3 sigma_n q such plays; preparation before s^0 is seen by S^fr and by F^4.
- *Partners in a set of density 0 with unusual S or unusual neighbourhoods.* The calibration then claims these few open pairs first
  (they have the smallest G), so they run out. The limit equations only need the tests, not that partners are typical.
- *Structure made later that treats N(x*) differently from D(x*,.).* This is visible in the first flag quantity (maximum over all earlier t);
  within the last two windows only a share O(delta_n) of the clocks can change.
- *Many critical rows in parallel, twins, a critical pair of two special rows.* Step (4) turns a critical pair into a positive density
  of typical partners of one special row, so rows of density 0 are never compared with each other.
- *Very short games* (sigma* = 0, only x* moves) and *t* before the first checkpoints*: all statements stay true, T is then trivial.
  This case shows the slip G1.

## Not checked

- (H_beta), that is the computer-assisted proof in pairrule/s1.tex; only its statement was compared.
- Sections 2 to 7 as a referee. They were read, and the proofs of the calibration theorem and of the lemmas on loads, fast partners
  and the last windows were followed once; nothing wrong was seen, but this does not replace a separate check.
- The full strategy of Section 3 was not simulated.
