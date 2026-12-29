# Check of `part2_v1.tex`, Sections 2 to 7

This report was written by AI agents. The checker did not write the draft. It is a check by reading and recomputing, plus small
programs; it is not a formal verification.

Scope: Sections 2-7 (calibration, strategy, first consequences, pair proposition, corner theorem, corner on the board), after reading
[P] Sections 5-9 and [R] Sections 1-3. The frozen copy also contains a part of Section 8 (up to Lemma `sthr`, no `\end{document}`).
It was only read once, see the end. No complete theorem is claimed in the draft, and none is confirmed here.

## Verdict
**No serious finding in Sections 2-7.** Every statement there was re-derived. All findings are minor or wording.

| Section | Verdict |
|---|---|
| 2 One-sided calibration | correct (m1, w1) |
| 3 Strategy | correct: budget, windows, class sizes recomputed (m2) |
| 4 First consequences | correct (m3, w2) |
| 5 Pair proposition | correct |
| 6 Corner theorem | correct; numerically the gain is at least 0.071 M, claimed is 0.01 M |
| 7 Corner on the board | correct (m4, m5, w3-w5) |

## Findings
Serious: none.

Minor (each repairable at once)
- **m1 (Section 2.2, weights).** "There are only finitely many kinds of tests" does not cover Lemma `sets`: there the number of bits
  L(|X|+|Y|) depends on the test, so this is one kind for every pair of sizes. *Repair:* give the test for (X,Y) the weight
  c n^(-C(|X|+|Y|)); the sum over all nonempty X,Y is at most c * (sum_a n^(a-Ca))^2, which is small for C >= 3.
  (Parameters such as s in [0,1] or u in [0,A] are continuous, but only finitely many different tests arise. One sentence is enough.)
- **m2 (Section 1/3, the last turn).** If there is no critical pair, t* is "the end of the game", and all statements are claimed for t <= t*.
  In the last turn Breaker may claim fewer than f_t pairs, or no pair is open afterwards. Then the step
  "sum_e G(e) - f_t G(e_t) <= f_t(v-m_t)" and m_(t+1) are not available. *Repair:* in this case let t* be the start of the last turn. (If a critical
  pair exists at t*, a pair is open, so all earlier turns were complete.) [P] has this restriction explicitly.
- **m3 (Sections 3, 7, dependence of C).** By the convention in Section 3 a letter C may not depend on K_1. But Theta_2 = K_1 L^3 kappa^(-3/2) enters the error
  of Proposition `pair` in the proof of Lemma `pay` ("C kappa^-1(kappa^-1/2 L q n L^3 kappa^-3/2 + ...)"). So this C depends on K_1. Harmless,
  because K_0 is chosen after K_1 and the term is beaten by L^(4-4K_0). *Repair:* say so.
- **m4 (Section 7.2, "flagged for the corner").** The definition says "for some type i that occurs before t*". Breaker must know the flags at the checkpoint, and this
  clause refers to the future. *Repair:* delete it. For a type without a claim so far E^i = 0, so nothing changes; Lemma `exc`(a) needs only the CL types with
  gamma_i <= 2C_0.
- **m5 (Section 7.2, Lemma `exc`(b)).** The two error parts are kappa nq and 10^-9 sqrt(kappa) nq, and the bound allowed is 10^-8 y nq >= 1.25 * 10^-9 sqrt(kappa) nq.
  So the final step needs kappa <= 0.25 * 10^-9 sqrt(kappa). True for large n, but it should be said, because the margin is only a factor 1.25.

Wording
- **w1** Corollary `use`(b): the case "or p = 0" never occurs (23/40 > eps/8).
- **w2** Lemma `lev`, proof: (1/n) kappa^(-1/2) L^2 q equals beta L^2 kappa^(-1/2)/q, so a constant is missing in "<= L^2 kappa^(-1/2)/q". The next bound is true.
- **w3** Lemma `trans`: r is a time in the statement and the function 1_{F_t(a)} in the proof.
- **w4** Lemma `most`: t'_a <= t_a is not used.
- **w5** Class P (the last corner class) is always empty: M_P < sqrt(kappa)/2 <= M. Harmless.

## What was checked, and how
**Theorem `cal`.** Signs and constants recomputed: |u| <= 1.575 sa + 2c rho <= 7.2c, u^2 <= 10.24 c sa + 16c^2 rho, coefficient of c sa: 1.92+10.3-23 < 0,
coefficient of c rho: 18.4c-1 < 0, Phi <= 41/39. Only decreases of F enter d, because only a lower bound for m_(t+1) is needed. Pairs closed in other steps only shrink the set over
which m_(t+1) is taken. Turns of another type have f = 0, v = m_t. Individual c_F are no problem, because sum s_F la_F Delta_F = sum_e G - f G(e_t) holds with the c_F inside G.
`cal_sim.py`: 180 random and adversarial instances (non-symmetric families, several types, different c_F, tests that jump, pairs closed by other steps): the inequality
Phi_(t+1)-Phi_t <= q(m_(t+1)-m_t) and (one) are never violated.

**Corollary `use`.** (a)-(c) recomputed, with the direction of the paid movement for every test in Sections 4-7:

| test | used direction | movement paid | value |
|---|---|---|---|
| `count`(a), `sets` | Pl <= Cl | up | 0 |
| `lev`(a),(b) | Cl <= Pl | down | 1, CL |
| `pair`, threats | Cl <= Pl | down | n + 2n Theta (times t_x; services only) |
| `pair`, edges to claims | Cl <= Pl | down | CLn (times T_k; selections) |
| (c1) | Pl <= Cl | up | CLn (admissibility returns once per k and type) |
| (c4) | Cl <= Pl | down | 0 |
| (t3) / (t6) / (t5) | Cl<=Pl / Pl<=Cl / Pl<=Cl | down / up / up | n / n / 0 |
| `exc`(a) / (b) | Cl <= Pl | down | n / 1 |
| row tests in `cdyn` | as needed | | at most 1 |

All of them are determined by the history before the turn once the parameters are fixed. The sets used before their time (C_{t'_a}(b), O_{t'_b}(a), C_{T(a)}(k), G, T_k, tau_k,
first and last claim) are parameters with nL bits. The tests with CL bits in `cdyn` and `exc`(b) use only sets known at s^0 (or r) and vanish before.

**`count`, `lev`, `sets`, `load`, `fast`.** No circle: `count`, `lev`, `sets` use tests whose movement does not depend on `load`; `load` uses `sets` at time t+1 <= t* and the claim (a) for time t.
Budget: steps (3)-(5) 9 L b_0 <= 0.09 kappa q + 9L, step (6) <= 2 alpha 50 qL <= kappa q/8. Three rounds of a service are needed and enough
(alpha^2 2q is about kappa^2 q/L^2 > ell, alpha^3 2q < ell). In `fast`: E <= 700 theta^2 n/(2800 theta q) = theta q (n/4q^2) <= theta q/8.

**Proposition `pair`.** Factor recomputed: (q/n)(2q/(beta n)) = 2/n against 2(1-eps')/n. `pair_identity.py` checks on small random positions with asymmetric selections, random pi and t_x that the sum over the threats is
c_T(x,k)+c_T(k,x), that the first two products are (2/q^2) sum dE c', and (p1): errors below 1e-15 in 1575 turns. The truncation at A = e^(2B) is harmless, since Q <= B is only needed at the times t_x.

**Corner theorem.** All numbers re-derived. `corner_check.py` minimises over Delta, <phi>, I with all errors at their maximum and the exact rearrangement minimum in (H6):
min (1-S-max h)/M = 0.116 in (ii), 0.071 in (iii) (at y about 1.5w), 0.128 in (iv), 0.245 for y >= 0.0101.

**Section 7.** B_0 = 4.3958 < 4.396, 4.396 + 1/(2(1-eps')) <= 4.897, (25/4)(1+eps)^4 4.899 = 30.63 < 31. `exc`(b): min of kappa g g' n^2/(L^5 q) and 144 qn/(g g') is at most 12 sqrt(kappa) n^(3/2) L^(-5/2) (g, g' for gamma_i, gamma_i');
with (CL)^2 pairs of types a factor L^(-1/2) is left. In `trans`: z - kappa n/q^2 <= 3/q, e_a+e_6 <= w^2/8 + kappa/100 + 5/q <= w^2/4 because w^2 >= kappa/4.
`cdyn` case 1 with O_{s0}(a) in place of O_t(a): both places where the set enters were checked. In (H6) a larger set is allowed on the board side
((t5) at s^0 plus a row test at x* with a set that is fixed from s^0 on). In (H1) its size is bounded by `count`(b) at time s^0 with w_0 <= (1+2c_3)w, and the waste between s^0 and t is at most c_3 sqrt(kappa) q^2,
which is needed only for w > 5e-6. So closings at a between s^0 and t do no harm.

**Power counts.** `power_counts.py` evaluates 27 requirements as powers of n and L for M = 1 and M = sqrt(kappa). None fails with kappa = L^K n^(-1/8); two are ties of constants (kappa against w^2 in `trans`, c_3 sqrt(kappa) q against w q in `cdyn`) and were checked by hand. Exactly critical in n (decided by L): `count`(a), Gamma <= ell,
the pair terms kappa^-3 and the load term in `pay`, (t5), (t6), `exc`(a) and (b), and the list budget at M = sqrt(kappa) (factor L^-3).

**Strategies tried against the claims (by hand; none works).**
- *One vertex a prepared over the whole game* so that all pairs ab violate (t3)/(t6)/(t5), or a is flagged: for each b only few such a exist, so the list has at most 8 kappa^3 n^2/L^5 pairs. All pairs at a are listed and closed in one window. Later preparation is seen by the row tests from s^0 on.
- *Playing k just before ak:* `fast` leaves 2 theta q plays; they cost 4 theta q^2 <= 0.5e-4 y q^2.
- *Many closings at v without plays at v:* in case 2 G = C_{s0}(v) is a lower bound for C_t(v) and v's level hardly changes; in case 1 see above.
- *Cheap claims at k in turns with small f at another vertex:* not admissible at k; `lev`(b) bounds their weight by kappa^3.
- *A pair that changes its class between checkpoints:* the lists have no class condition, so "not on the list of s^0" is available for every pair that is open at sigma_p.
- *x\* played from level 0 to 1-sqrt(kappa) inside one window:* allowed (a window has far more than q turns), covered by the row tests with data frozen at s^0.

## Remarks outside the task
- *For the missing final section:* step (4) uses Z after Maker's move and after steps (1)-(3), `cdyn` uses Z at the start of the turn. The difference is at most 2/q, far below delta_0 M. So a pair claimed in step (4) has 1-Z_t < 3 delta_0 M_t and belongs to p++ at time t, as `cdyn` needs.
  A pair that becomes critical needs about c delta_0 M q plays at one end while it is bad, so about c delta_0 kappa M n/L pairs are claimed; this beats C' c_nu kappa M n/L for small c_nu. The constants fit.
- *Section 8 (one reading, less careful than the rest):* no error found in `every`, `smooth`, `mflag`, `last`, `rowsb`, `mlist`, `sthr`. Wording: "|la_t(y)-la_{v'}| <= 0 up to errors" in `sthr`(b). The step from there to the (e, e-bar)-rows of [R] is not in the file.

Programs: `cal_sim.py`, `pair_identity.py`, `corner_check.py`, `power_counts.py` (all run in under 15 seconds).
