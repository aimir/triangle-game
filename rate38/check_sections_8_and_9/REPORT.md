# Check of `part2_v2.tex`, Sections 8 (middle region) and 9 (conclusion), and the interplay of all parts

This report was written by an AI agent that did not write the draft. No human has checked it. It is a check by reading and recomputing,
plus small programs. It is not a formal verification. Object: the frozen copy `part2_v2.tex` in this folder (603 lines).
[P] = `polyrate/sqrt2_poly.tex`, [R] = `o1/robust.tex`. Taken as given: Proposition A:cert of [P] with its computer step, and [R, Theorem all].

## Verdict
**No serious finding.** I could not break any statement of Sections 8 and 9. The deduction of the theorem from the propositions is complete, given [P] and [R].
All findings below are minor or wording. Sections 2-7 were re-derived too (faster than 8 and 9): nothing serious there either.

| Statement | Verdict |
|---|---|
| 8.0 coarse/fine errors, order of constants | correct, no circle (see "Constants") |
| Lemma `every` | correct |
| clock, strip bound, (K1)-(K3), "true rows lie in K_s" | correct; also tested on real positions (`board_check.py`) |
| Lemma `smooth` (a), (b) | correct (m1 concerns only the checkpoint 0) |
| Lemma `mflag` (F1), (F2) free, (F2) hits, (F3) | correct |
| Lemma `last` (a)-(d) | correct (m2, w1) |
| Proposition `rowsb` (threats, levels, M3, M4) | correct |
| Definition `mlist` and its budget | correct |
| Lemma `sthr` (a), (b) | correct (m1, w2) |
| Proposition `rows`: (R1), (R2_e), (R3_e), (R4_e), e <= 1e-14, e-bar = 0 | correct; algebra also tested numerically (`rows_algebra.py`) |
| Propositions `mstat`, `mdyn` | correct (m1) |
| Section 9: many bad pairs, contradiction, budget, error term, all n | correct (m3, m4) |
| Propositions `cstat`, `cdyn` (as far as Section 9 uses them) | correct |

## Serious findings
None.

## Minor findings (each repairable at once)
- **m1 (Section 7.4 and `mdyn`, `sthr`(b): "the list of this checkpoint is empty" at time 0).** For the corner classes this is true. For the middle class (L2) is not about closings
  and plays only: it compares w_0 with u_0, and the smoothing starts from the element of smallest norm (H = 0), so u_0 is in general not w_0. (S1) and (S2) allow pairs x,y with
  |<<(w_0-u_0)(x,.) w_0(y,.)>>| > eps_2. (By (S2) with chi = 1 it is at most eps_2 + 1/n, so the excess is tiny, but the list need not be empty.)
  Then the step "x*y is open at sigma_m, so it is not on the list of s" is not justified for u <= 1, where s^0 = sigma = 0 and nothing was closed before.
  *No harm:* for u <= 1 the proofs of `sthr`(b), `mdyn` use only (L0) and (L1), and these are trivially satisfied at time 0. *Repair:* say this, or put u_0 = w_0 (add w_0 to the list U; (S1), (S2) are trivial).
- **m2 (Lemma `last`(c), convention for C).** "V-down <= C L^13 kappa^-3" contains K_1 (through Theta_1), but by Section 3 a letter C may not depend on K_1. Harmless, since K_0 is chosen after K_1.
  *Repair:* one sentence, or write K_1 L^13. The same holds for C L^14 kappa^-3 q <= kappa n.
- **m3 (last turn).** If t* is the end of the game, the last turn may have fewer than f_t free claims, and then Theorem `cal` does not cover the state after it. Section 9 needs only a time t* at which a critical pair is open,
  so all earlier turns were complete. *Repair:* let t* be the start of the first incomplete turn, if there is no critical pair before.
- **m4 (statement of the theorem for small n).** "With a large C" is not monotone in C for n = 2, because (ln 2)^C tends to 0. For n = 2 the claim is trivial (no triangle in K_2, sqrt(2n) = 2), for n >= 3 we have ln n > 1.
  *Repair:* write n >= 3, or add this remark. Also q*(n) is not defined in the draft (it is in [P]); as it is an integer, say that Breaker uses at most floor((1+kappa)q) claims.

## Wording
- **w1** `last`(d): "the loss of X is, up to fine errors times n that do not contain a relative error" is not understandable. Meant: up to an additive error C(kappa n + ell q + L^2 q). Also a_y(z') is not defined there
  (first time T >= s with Psi_{T,s}(x,y) > z').
- **w2** `sthr`(b): "|la_t(y) - la_{v'}| <= 0 up to errors" should be "|la_t(y) - la_{v'}| is at most a coarse plus a fine error".
- **w3** `sthr`(b): t may depend on y. This is allowed, because (S1) is used with phi = D^{<=i}_{t*}(x,.)/C_1 and H^i_{t*}(x,.), which depend only on i, and because Lemma `every` is uniform in t. One sentence would help.
- **w4** `mflag`: "the parameters u_s and J have Lambda_m bits" - the numbers tau_x^s(i), on which the list U depends, are parameters, too (CnL bits, so nothing changes).
- **w5** `mdyn`: C'' must not depend on C_1, R either; it does not (it is about 26, see below), but the text could say where the C_* rho_0 n + C L^2 q further vertices go: below sqrt(c_nu) kappa n/L for large n.
- **w6** `rows`: x itself may occur as a partner in its own row and in the row of y with another tuple (u_s(x,.) in place of v). [R] allows this (kinds need not be consistent); the text says it only in brackets.

## What was checked in Section 8

**Constants, no circle.** The order is C_1, R | eps_2, xi, e_1 | c_nu, c_rho | K_1, K_0, n_0.
- coarse: 10/C_1 + 4C_1/R in (thr), 5/C_1 + 2C_1/R for levels, varsigma_1 = 20/C_1 + 20 C_1/R (explicit, so P_v^i is well defined before the errors are known), varsigma_2 = C C_1^2/R with an absolute C (beta <= 3 and the factor 3 in e^{-3d''}),
  varsigma_3 = 4C_1/R + C_1 varsigma_2 = O(C_1^3/R), varsigma_4 = varsigma_1 + varsigma_3 + 2C_1/R. No constant like e^{3 C_1^2} is multiplied to a coarse error; A occurs only in o(1) terms.
- fine: eps_2 is multiplied by C_1 R_1^2 (sums of components), e_1 by C_1, sqrt(c_nu) by an absolute constant, sum over R_1 cells in eta. All are C_*(C_1,R).
- xi before e_1 is needed in `every` (8 e_1 <= xi/2) and `mflag` (C' e_1 <= xi/4): this is the order of the text. c_rho after c_nu is needed for the budget of (L2): yes. c_nu is used in the final contradiction with constants C', C'', c_7 that do not depend on any chosen constant: yes.
- eps = 1e-4, delta_0, c_3, c_5, c_6, c_7 are absolute.

**Lemma `smooth`.** 1. X with one sign has at least rho_0 n/2 rows, the sum is linear in phi, so phi = +-1 is enough and a step has 2n + C bits. 2. The change -2 eps_2^2|X| + eps_2^2|X| <= -eps_2^2 rho_0 n/2 is right, the projection is done row by row
and does not increase the distance to w, since w(x,.) is in K_s(x). 3. Self-tests: chi is computed from the present u (or v), the decrease is eps_2^2 per step; closeness of all rows with respect to the *final* u holds, because the loop stops only then.
4. Bits: 2m/(eps_2^2 rho_0) steps with 2n + C bits and mn/eps_2^2 steps with CL bits, together C(n L^2/(c_rho kappa^2) + nL) <= kappa^-2 L^3 n for large n. 5. In (b) no set of vertices is a parameter: CL bits. This is what makes the row tests of `last` legal.

**Calibration: direction, movement, bits** (all tests only for the regular types, bar g = C_1):

| test | used direction | movement paid | value | bits |
|---|---|---|---|---|
| `every` 1 / 2 | both / Pl<=Cl | - / up | 0 / 0 | L / nL |
| (F1) for fixed y | Pl<=Cl | up | 0 | nL |
| (F2) free: F, then F(1-S) | Pl<=Cl, then Cl<=Pl | up of F, down of F(1-S) | <= 2n+1, <= 3n+1 | Lambda_m |
| (F2) hits, first test | Cl<=Pl | down | 2n+1 + 1.5 n Theta_1 (services) | Lambda_m |
| `rep` (one x) | Cl<=Pl | down | n (times T_k) | nL |
| (F3) | via `pair` | - | n + 2n Theta_1 | Lambda_m, and CnL for one x |
| `last`(a) | Pl<=Cl | up | 1 | CL |
| `last`(b): F, then F varrho | Pl<=Cl, then Cl<=Pl | up, down | <= 4 | CL |
| `last`(c),(d) | Cl<=Pl | down | 1 + (n/ell)(3Theta_1/q) | CL |
| `last`(c),(d), second step | Cl<=Pl | down | 1 | nL |

All functions are determined by the history before the turn when the parameters are fixed: S_t, c_x(t), N_t^reg(k), O^u_t(x) are known; J_x, u_s, T_k, g(xk), t_x, a_y(u) are parameters; O_s(k), N_s(k), D_s, the list J_s(x) are known from time s on and the row tests vanish before s.
The v of `rowsb`(2) depends on the whole game up to t*, but its sets are members of J_s(x), which is known at time s. So the number of the set is enough (CL bits). This is the critical point of the section, and it is right.
varrho_t decreases only when x is played: closings at x or k lower S^fr, because O_s(k), N_s(k) are frozen and O_t(x) shrinks.

**`rowsb`.** For every y at most one claim xy exists, so i', j and T depend on y only; d_y is a function of y. The one-sided inclusions were checked one by one, and by program on positions of real games
(random, star and greedy Maker, n = 40..110): D_T(x,.) <= D^{<=i'}, 1_{O_T(y)} <= H^j_s + strip, D_{min(T,s)}(k,.) >= D_s^{<=j-1}(k,.), 1_{O_{T_k}(x)} >= H^{i'}, H^i(y)=1 implies y in O_{t_x}(x), t_x' = nq tau_x^s(i), q'-q <= d', tau_x(i)-tau_x(i-1) <= 2/R.
(M3): 1-S_T(x,y) >= h(level of x) is used for the *claimed* pair xy, which is open, so (hyp) applies; the free claims are counted by (F2) with S of the claimed pair. (This is the point at which an older version of [R] was wrong; here it is right.)
(M4): the thresholds z give at most n+1 sets for each v, i; F3 costs xi for each z and is integrated over z in [0,1]. For t_x <= s (F3) at time t_x, for t_x > s `last`(d) with Psi_{t_x,s}: both cases are covered.

**`rows`: is it really an (e, e-bar)-row of [R]?** Mass 2/q^2, bar D = (1-kappa_5)(beta/2) D: block length (1-kappa_5)D/n, density of free claims 2 rho bar D = beta rho D, hits beta H U, 2<E_t',E_t> <= beta q^j_{v_K}(Z): all factors right.
(R2_e) holds with eta = sum (e^{i'})^+ + beta(varsigma_4+fine) D^{<=R_1}, whose mean is a coarse plus a fine error, because <<D^{<=R_1}>> <= 1 + fine (no factor C_1 here). (R3_e): the partner row (K up to cell j-1) needs only (R1), (R2_e) with the same e, and K is not flagged; e-bar = 0, since G_t is
defined with the exponential. (R4_e): f and f' are lowered by definition, error 0; the loss is (M4) times C_1. Point o: H = 0 and D = 0 there, fine. e <= 1e-14 is possible by the order of the constants. Flagged partners carry mass <= C_1|B|/n = o(1).
`rows_algebra.py` builds the rows from random systems u, v in K_s and checks (ord), the exponent, (Glow), (chg), (R2_e), the end of the row and the last inequality for both rows, each with its explicit error terms: never violated (240 systems).

**`mlist`, `sthr`, `mstat`, `mdyn`.** (L2) is needed in both orders and the definition has both. `sthr`(b) uses the frozen O_s(y) and N_s(y), so many closings at y after time s do no harm; the clock condition is needed only for plays at y.
At s the clock of x* is at most c_{x*}(t) <= b_i, so tau^s(i) = s/nq as `rows` requires. All pairs of m++ lie outside C^(1), so the approximate levels lie outside C^(0).

## What was checked in Section 9
1. *Time 0.* S = 0, h(0) = 0, so Z = 0, M = 1, not critical, not bad: t* > 0. For u <= 1 we have sigma = 0.
2. *At sigma the pair is not bad or not in K+.* For u >= 2 the list of s_{u-1} is closed at s_u < t* (strict), x'y' is open at t*, so it is not on that list; the lists have no class condition, so it does not matter in which class the pair was at that time.
   If it is in K++ at sigma, `cstat`/`mstat` give 1-Z >= 3 delta_0 M > 2 delta_0 M. If not, it is not in K+. So t_1 exists.
3. *Many plays.* Z falls by closings and rises by at most 1.5/q per play at an end (text: 2/q), so only the upward direction is used, and closings between t_1 and t* do no harm. m >= (delta_0/3) M_{t*} q, M_{t*} >= M_K/2 (corner) or >= 1/100 (middle): right.
   Leaving C^(j+1) from C^(j) needs a change of at least 1.8e-5 M in w or y (computed, `classes_and_powers.py`; text: 1e-6 M), leaving the M-window at least M_K/8.
4. *Step (4).* At step (4) of turn t the levels are those of time t+1 and there are more open pairs, so S and Z are not smaller than at time t+1 and M is the same: x*y* is bad and in K+, and it is not claimed. So b_0 other pairs x*v are claimed for this class
   (pairs that were taken for other classes only make the pool smaller, and the pool is not exhausted). At time t: 1-Z_t <= 2 delta_0(M_t+1/q)+2/q < 3 delta_0 M_t, class K++ since 1/q < c_6 M_K. t(v) in [sigma, t*). All v are different.
5. *Count.* c_7 = min(c_6, delta_0/300)/2 = 1.7e-9, |Y| >= (c_7/50) kappa M_K n/L = 3.3e-11 kappa M_K n/L.
   `cdyn`: C' = 7/c_3 + 1 = 7e5, so c_nu < 4.7e-17. Its condition for (A): 3520 sqrt(c_nu) <= 1.25e-5, so c_nu <= 1.2e-17.
   `mdyn`: sum of the clock increments in three windows <= (3 + 6 + 7.8 beta) nu_m n < 25.4 nu_m n, so C'' = 27 and c_nu < 1.6e-24. All three bounds are absolute, so c_nu can be chosen after the other constants. The orders fit exactly: both sides are kappa M n/L.
6. *Budget.* 9 L b_0 + kappa q/8 <= .09 kappa q + 9L + .125 kappa q < kappa q. Lists: middle 2(kappa^2/L^4 + CL^2 q/n + C_* c_rho kappa^2/L^2) n^2 against c_nu kappa^2 n^2/(100 L^2); corner 8 kappa^3 n^2/L^5 against at least c_nu kappa^3 n^2/(400 L^2). Both right for large n.
   A window has at least nu_K nq - 1 turns and closes at least kappa nu_K n^2/(100L) list pairs.
7. *Error term.* q <= sqrt((2+kappa)n)+1, 2+kappa <= beta <= 2+2kappa, (1+kappa)(1+kappa/4) sqrt(2n)+2 <= sqrt(2n) + C L^{K_0} n^{3/8}. n < n_0: see m4. Powers of n: only `mflag` with Lambda_m and `last`(c),(d) are critical in Section 8 (kappa^4 q against powers of L, K_0 > 3.5 is enough there; the largest power elsewhere is L^21 in Gamma <= ell, so K_0 >= 6 is enough).

**Coverage of pairs.** Every open pair before t* has M >= sqrt(kappa)/2, so it has exactly one class. y <= w/4: trivial bound in `cstat`, `cdyn`; in the middle class nothing special is needed, [R, Theorem all] covers all levels outside C^(0). First windows (u = 0, 1): all tests start at time 0, nothing is flagged, `smooth` and `last` with s = 0 are meaningful
(N_0 = empty, O_0 = everything); see m1. A change of class between checkpoints: the final argument uses only the class at t* and its own windows, with K+ and K++ as buffers.

## Strategies of Maker tried against single claims (by hand, none works)
- *Prepare x\* until its row violates (F1)-(F3):* possible for few vertices only (kappa^2 n/L^4), and then all pairs at x\* are listed and closed in the next window. Preparation after s^0 is seen by the row tests of `last`, which start at s^0.
- *Raise the level of x\* from 0 to 1-sqrt(kappa) inside the last windows* (a window has far more than q turns): the tuple v of `rowsb`(2) is taken at time t*, its sets are in a list known at s^0. Cells passed after s^0 all have tau^s = s/nq, and (ord) still holds.
- *Play k just before x\*k:* `fast` leaves 2 theta q such plays; they cost 4 theta q^2, a fine error.
- *Close many pairs at y without playing y:* used only as O_t(y) inside O_s(y), upper bound for S; no loss.
- *Turns with very small f (large g):* at each vertex at most 5q/C_1 plays are not regular (this uses (hyp) at both ends). Non-regular free claims elsewhere only close more pairs, and (M3) is one-sided.
- *Let the pair be bad, recover by closings, become bad again:* t_1 is the last good time, only the rise of Z after it is used.
- *Jump between classes just before t\*:* costs c_6 M_K q plays at one end, during which x\*y\* is not in K+; from t_1 on the pair is in K+ all the time.
- *Self-tests:* the bad set P_v^i depends on v; Maker cannot use this, because v is one of e^{CL} tuples and all their sets are tested.

## Sections 2 to 7 (second reading, not the main task)
Re-derived: Theorem `cal`, Corollary `use`, `count`, `lev`, `sets`, `load`, `fast`, `pair` (factors 2/n on both sides, movement, second-order terms), the corner theorem (all numbers), `pay` (4.396, 4.897, 30.63 < 31), `most`, `exc`, `trans`, `cstat`, `cdyn`. No serious finding.
One wording point: "flagged for the corner ... for some type i that occurs before t\*" refers to the future; delete the clause, since E^i = 0 for a type without claims so far.

## Limits of this check
[R, Theorem all], Proposition A:cert of [P] and its interval computations were not checked again. The programs test algebra and one-sided inclusions, not the asymptotic statements: with the constants of the proof (C_1 at least about 1e16, c_nu about 1e-24 or less) no simulation can reach the range of n in question.

## Files
`rows_algebra.py/.log` (Proposition `rows` on 240 random smooth systems), `board_check.py/.log` (one-sided inclusions of Section 8 on 150 games), `classes_and_powers.py/.log` (class geometry, constants of Section 9, powers of kappa, q, L). Each runs in under 2 minutes on one core.

## Repairs
Written by the same AI agent, after reading the full diff between `part2_v2.tex` and `rate38/upper38.tex` and every place in the new file that uses t* or u_0. By reading only; no new program,
except that the three .tex files in `rate38/` were compiled again (no undefined reference, same text as the .pdf files there).

**All findings that needed a repair are repaired, and I found no new serious or minor error.** What is left is wording (r1-r5).

| Finding | State in `upper38.tex` |
|---|---|
| m1 (list at time 0) | repaired: u_0 = w_0 is put into the list U. w_0 is in K_0, (S1), (S2) are trivial, (L0)-(L2) are empty, Lambda_m does not change. Nothing uses that u_0 comes from the algorithm of `smooth` |
| m2, and m3 of the other report (K_1 in C) | repaired in Section 3. The lemmas named there (`pay`, `mflag`, `last`) are all the places where Theta_1, Theta_2 enter an error term |
| m3, and m2 of the other report (last turn) | repaired by the new t*, see below, r1 and r2 |
| m4 | repaired: n >= 3, q*(n) defined, integer part of (1+kappa)q |
| w1-w5 | repaired. In w1 the error C(kappa n + ell q) is right, and a_y(z') is defined correctly |
| w6 | text unchanged. No repair is needed: the remark in brackets in the proof of `rows` says it |
| other report m1, m4 ("flagged"), m5, w1, w2, w3 | repaired; numbers recomputed (5/4 * 1e-9 sqrt(kappa) = 1e-8 * sqrt(kappa)/8; beta <= 3) |
| other report w4, w5 | text unchanged, harmless remarks |

**The new t\*.** In every turn t < t* at least q pairs are open after Maker's play, so threats + free claims = q can be completed, and `cal` holds at the start of the last turn. Whether a turn is the last one is known at its start.
Checked: `count`, types, steps (1)-(6), `load` at t+1 <= t*, `fast`, closing of lists at s_{w+1} <= t*, `sig`, `cdyn`, `mdyn`, `last`, `rowsb`(2), Section 9. If a critical pair is open at t*, all earlier turns were complete, and Section 9 works as before.
In the last turn 1-S >= 1-Z > delta_0 M > 0 for every open pair, so there are fewer than q threats, and Breaker claims everything that is open. Right.

Wording that is left:
- **r1 (definition of t\*).** Better: t* is the *first* time at which one of the three things happens (critical open pair with levels <= 1; level > 1; start of a turn with fewer than q open pairs after Maker's play), or the end of the game.
  In the present order of the cases a level > 1 that appears for the first time after the last turn would give t* = end of the game, and the incomplete last turn would be a turn < t*. This cannot happen (`count`(c) at the start of the last turn gives
  level <= 1 - sqrt(kappa)/2, and one play adds 1/q), but the text does not say so.
- **r2 (`cal`, remark after the proof).** If exactly q pairs are open after Maker's play, or if the other claims close the rest, then no pair is open at t* = end of the game, and m_{t*} is not defined. "But the game is over" does not prove (one) at this time, although
  `count` is stated for all t <= t*. *Repair:* put m_{t+1} = v in this case. The proof gives Phi_{t+1} <= 1 + qv + 1/40 with qv <= Phi_t/40, so Phi_{t+1} <= 2 still holds. (Section 9 does not need this time: no pair is open.)
- **r3 (introduction, "it costs him something only if ...", "most tests cost nothing").** Literally false. Every test has a basic error (q/c_F) ln(2/w_F) + 23 c_F A_F, and most tests do have some movement in the wrong direction (n or CLn, from the times t_x, T_k).
  True is: there is an *additional* cost only if the function moves in the wrong direction, and for most tests it is not larger than the basic error.
- **r4 (introduction, "Many of the estimates are sharp for the same value").** "Sharp" can be read as "cannot be improved", and nothing like this is proved. Meant: many estimates in the form used here just work for kappa = n^(-1/8) up to logarithms (they need kappa^4 q >= a power of L). This is true:
  `load`, `pay`, (t5), (t6), `exc`(a), `mflag`, `last`. Also "the reserve is of order max(w,y)": proved is *at least* of this order.
- **r5 (`mflag`).** Its proof says that C does not depend on K_1, Section 3 says that it may. Both are true (Theta_1 <= kappa^-2 for large n), but one of the two is superfluous.

The rest of the introduction is right (threats, corner, w >= about sqrt(kappa), errors below sqrt(kappa) and below kappa, constant precision in the middle by [R], shorter windows for a smaller reserve).

**`rate38/README.md`** (version of 29 December, 06:53): accurate. Checked: the statement; 27 pages; Theorem 5 of `robust.pdf` is [R, Theorem all]; `discrepancy` is used only in Section 4 of `robust`; `formal/README.md` claims the main term only (and q*(n)-sqrt(2n) -> infinity); "below 1/10000" is the
rough count in `polyrate/README.md`; the lower bound agrees with the statement in `lower/lower3.tex` (I did not check its proof). Two small points: `upper38` also uses Definition 4 of `robust.pdf` and repeats the proof of its Theorem 1 with a larger constant;
and "what they found is repaired" is true for everything that needed a repair (w4, w5, w6 above are unchanged). The copy of this report in `rate38/check_sections_8_and_9/` does not have this section yet.
