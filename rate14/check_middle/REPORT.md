# Check of `middle.tex` (middle region for kappa^2 q >= polylog) and of its interplay with `corner.tex`

Written by an AI agent that did not write the texts. No person has checked this report.
Objects: `middle_frozen.tex` (md5 7c35562153bcbbeb0f578e6be9a2a8e0) and `corner_frozen.tex` (md5 2c4805b9d0d2dee45fe8942c07f6fc66) in this folder; both were still identical with the originals at the end of the check.
Short names: [M] middle.tex, [K] corner.tex, [F] fast.tex, [Q] part2.tex / upper38.tex, [R] robust.tex, [P] sqrt2_poly.tex. L = ln n.

## 1. Result

**No SERIOUS finding.** I found no false statement that is not repaired by one sentence, and no circularity. The exponent 1/4 survives, *given* the cited results (Section 7) and the corner proofs, which I did not check.
As written, [M] alone has one real defect, M1: it must say that (M3) is the last step of a turn. In the common strategy with [K] this is already the case.
With the common load step K_0 >= 26 is needed instead of the values 12 and 15 named in [M].

| Statement in [M] | Verdict | How checked |
|---|---|---|
| (cal), regular turns | follows from [Q, Cor use] and also from [F, Cor use] | re-derived |
| Lemma `every` (a)-(d) | correct | re-derived |
| Lemma `cup` | correct | re-derived; 4 strategies, 25 925 rounds |
| Clocks | correct | re-derived; real games |
| Steps (M1), (M2) | correct | re-derived |
| Step (M3), Lemma `load` | correct **if (M3) is the last step** (M1 below) | re-derived; (b), (c) in toy games |
| Lemma `fast` | correct | re-derived; 293 non-vacuous adversarial runs |
| Lemma `change` | correct | re-derived |
| Lemma `mono` | correct | re-derived; real games, also cases in which K_s is not contained in K_s' |
| Lemma `slow` (S1)-(S3) | correct | re-derived; construction run literally on 4 toy games with replay from the parameter alone |
| Lemma `single` | correct | re-derived |
| Lemma `mflag` | correct | re-derived, test by test |
| Lemma `partners` | correct | re-derived; toy games |
| Lemma `last` (a)-(d) | correct | re-derived |
| Prop. `rowsb` (M3), (M4) | correct | re-derived for both cases; inclusions tested in real games |
| Prop. `rows` | correct, given [R, Theorem all] | re-derived; algebra on random systems |
| Lemma `short` | correct, induction not circular | re-derived |
| Theorem `mid` | correct with M1 | re-derived |
| [K] Section 1.2 (N1)-(N3), as far as [M] is concerned | correct; new powers in Section 4 | every use of ell, Theta, (M3), e_1, K_1 |
| [K] Prop. `together` | correct as a conditional statement (W4) | re-derived |

## 2. Findings

### SERIOUS
None.

### MINOR
- **M1 (order of the steps, Section 3 and Theorem `mid`).** [M] says "the rest of the kappa q other claims, and the way in which they are used, are arbitrary" and "pairs closed for other reasons do no harm". This is not true for claims made *after* (M3) in the same turn. Up to about kappa q of them may be at one vertex z, and then |P_{t+1}(z)| can be about kappa q, but Lemma `load`(a) claims 4 ell, about 4 kappa q/L^6. All later uses of (a) (hits in (F2), (F3), Lemma `last`(c), (d)) would lose. *Where the proof breaks:* "Hence the loads after turn t, without the pairs closed in step (M3), are at most 2 ell" presupposes that everything else was closed before (M3).
  *Repair:* add "(M3) is the last step of the turn; all other claims are made before it". Nothing else changes. [K, (N3)] and the list of steps in [K] say this, so the combined theorem is not affected.
- **M2 (numbers K_0).** With the common step (K1), ell = kappa q/L^12, the conditions named in [M] change (Section 4): (serv) needs K_0 >= 18 instead of 12, and Gamma <= ell needs K_0 >= 26 (it needs 14 already for the step (M3), and is named in [M] only in the remarks). Lemma `mflag` is unchanged. Only constants change.

### WORDING
- **W1.** The names (M3) and (M4) are used twice: for the step "Loads", and for the two inequalities of Proposition `rowsb`. In the combined text (K1)-(K3) are conditions of the sets K_s(x) in [M] and Breaker's steps in [K]. Rename one of each.
- **W2.** Lemma `slow` and Definition `flag` are for checkpoints r_j < t*, but Lemma `mflag` speaks of Phi_{t*}. If t* is itself a checkpoint, say that no vertex is flagged there (or that Phi_{t*} means the vertices flagged before t*). Flags at t* are never used.
- **W3.** [Q, Prop pair] asks for an "absolute constant" B with Q <= B. Here B = 3C_1^2/2. This is legitimate, because the constant in that proposition depends only on B and e_1, but say so.
- **W4 ([K], `together`).** "If he can also make all free claims, and a pair is open after them, then t*+1 has the same properties": the definition of t* asks for an open pair after the *whole turn*. If the other claims close the last open pairs, the game is over and Breaker has won, too. One half sentence.
- **W5.** [K] demands in the definition of t* that a pair is open after every turn t < t*, [M] does not. [K]'s t* is a special case of [M]'s, so Theorem `mid` applies. Use [K]'s definition in both (in [F, Theorem cal] m_{t+1} is not defined on a full board; [Q] in the version upper38 handles this case).
- **W6.** [M] and [K] cite `o1/part2/part2.tex`. The corrected text is `rate38/upper38.tex`. I compared lines 1-215 of both (Section 2, loads, Prop pair): the differences there do not touch what [M] uses, and Prop pair is identical.

## 3. What was re-derived, lemma by lemma

V-up, V-down is the sum over the turns of the largest increase or decrease over the pairs that stay open (the definition in [Q], [F]). "Known" means: determined by the history before the turn and the stated bits.

**Lemma every.** (a) 1-S >= h(la) on Maker's pair, g > C_1/(1+e_1) gives min(la,1-la) <= 2.2/C_1; f_t > 0, since f_t = 0 would force both levels to be 0 and then S = 0. Closed per turn: Maker's pair, q for threats and free claims together, kappa q. (b) two uses of (cal), V <= 1. (c) parameters Y, t'_y, t_y and the closing times at x: nL bits; V-up = 0; |Y|(xi - 4.4 e_1) <= C L^2 q. (d) f_t >= cq in regular turns; the constant depends on C_1, e_1 and not on K_1, which is needed for the choice of K_1.

**Lemma cup.** a_k(rho) <= a_{k+Gamma}(rho-1) + A/(k+Gamma); k_I >= n-Gamma+1 and W <= (n/Gamma-1)A give a_{k_I} <= A/Gamma; the sum of 1/(1+i Gamma) over i >= 1 is at most (ln n+1)/Gamma. Correct.

**Lemma load.** Sum of the served loads <= 4 ell Gamma + 2.2q <= 50qL. Cost <= 200 C_0 kappa q/K_1, so K_1 >= 1600 C_0 is enough. Per-turn growth 2.2q contains the claims of (M3) of the turn before. After the turn: 2 ell from before (M3), Gamma <= ell from services of others (at most one pair per served vertex), and alpha^3 2q <= ell, or nothing, from the own service. See M1 for the order. (b), (c): correct, by inspection of the three sets.

**Lemma fast.** Correct. The point where care is needed: v' is the end that reaches ceil(eps_0 q) *later*. From then on xk is fast and open after each play of v'; it is not claimed, so b_0 *other* fast pairs at v' are, with different other ends in A.

**Lemma change.** The growth in one round is <= L^-3 because n/q^2 <= 1/2. The bound 2L^-2+2L^-3 is also right for a vertex that is chosen in the unfinished round, and for one that was never treated (a_t = 0).

**Lemma mono.** The step that matters is K'_s in K'_{s'}. A cell i that is reached at s has tau^{s'}(i-1) = tau^s(i-1), while tau^{s'}(j) >= tau^s(j). Without "reached" the inclusion is false (the program finds 17 such cases in 180), so the definition of K' is really needed.

**Lemma slow.** This is the new idea; I tried hardest here.
- u_{j-1}(x) is in K'_{r_{j-1}}(x), so in K'_{r_j}(x): no projection is needed when j changes, and the potential N grows only by renewed rows, <= m_c for each, <= 3/eps_0 renewals per vertex (clock <= 5/2).
- The old row w_{s'}(x), s' <= r_j, is in K'_{r_j}(x), so the nearest-point map does not increase the distance. The norm in which "nearest" is meant is the one of N. Correct.
- Step 1: decrease >= 2 eps_2^2|X| - eps_2^2|X|, |X| >= rho_0 n/2. For fixed X, alpha and sign the sum is linear in phi, so phi with values +-1 is enough: 2n + CL bits. Step 2: decrease >= eps_2^2; chi is recomputed from its number, u and tau^{r_j}. A step may destroy (S1') or (S2') elsewhere; this costs further steps, but the total is bounded by the potential.
- Bits: C/rho_0 steps with 2n+CL bits, Cn steps with CL bits, nR_1 numbers tau: C(nL^6/kappa + nL) <= Lambda.
- The *decoding* uses no game data: reached cells and tau^{r_j} follow from tau^{t*} and r_j. This matters, because in Lemma mflag the tests are active *before* r(x). The program replays the sequence from the parameter alone and gets identical arrays.

**Lemma single.** At most m_c/eps_2^2 steps with CL bits each, starting from a point known at s. K_s(x) (not K'_s) is right here, because w_r(x), r > s, is in K_s(x) only.

**Lemma mflag.** The parameter fixes (u_j), tau^{t*}, X, r(x) and the number of J_x in the list J_j(x), r_j = r(x). So J_x is determined by the parameter alone, although it is "known" in the game only at r(x).
- *Different checkpoints in one test:* r(x) enters only by the factor 1[t < r(x)], one more change per x. V counts at most 3n turns with a change <= 1. The left sides of (F2) contain only turns T < r(x). No union over checkpoints is needed.
- (F1): Lemma every(c) for each y, all t: at most C L^2 q n bad pairs, each x in X has more than rho_0 n of them.
- (F2) free: V-up(F) <= 3n, V-down(F') <= 3n + (2/q)(nq/2) = 4n. (F2) hits: V-down <= 3n + 1.5 n Theta <= 2n Theta; loss 4 ell per play at x, <= q plays; (rep) has error C L^2 q per x after multiplication by q/n.
- (F3): the proof of [Q, Prop pair] was read again with regular types only. It uses Breaker's steps only through load (a), (b), the count nq/2 of turns and |N_T(k)| <= q. 2Q = beta<<D D>> is right. Error C(Lq(Lambda+n Theta) + ell nq + L^2 nq).
- The lemma does not use lists, rounds or Lemma short. So there is no circle.

**Lemma partners.** Let x be flagged at r_i. (frozen): if c_k grew by more than eps_0 from r_i to T, then the last finished treatment r' of k started after r_i, so x was in Phi_{r'}, and kx was on that list and is closed at time T. Used: r' + N <= T <= r, so r' < r and the induction hypothesis (short lists) is available. A pair that was put on *no* list because k was treated in a round that began before r_i is no problem: then the growth is counted from r' <= r_i. (a) <= 2 eps_0 q plays before r_i (Lemma fast), then the plays with k in A_{i-1}: <= 1+|A_{i-1}|/b_0 by (M1). (b) <= 20 nu n/eps_0.

**Lemma last.** All four tests are row tests at x that vanish before s, and everything frozen (J, O_s, N_s, D_s) is known at s; J costs CL bits as a number in a list known at s. How long ago s is does not matter. (b) S_T <= S^fr_T + |N_T(k)\N_s(k)|/q, exceptional plays cost 3 eps_0 q^2, the others 2 eps_0 q^2. (c) V-down <= 1+(n/ell)(3 Theta/q). (d) loss and gain have the same main term (beta/n) sum g c'; the quadratic terms are <= C sum u_T^2/n <= Cq; the integral over z' uses one test with nL bits for each z'.

**Prop. rowsb.** For both cases (F1)-(F3) are false at s for the same u_j and the same list J_j(x) to which v belongs; in case (2) for a flagged x this is the checkpoint r_{i-1}. (thr): for T >= s the first part is split into N_s (F1) and N_T\N_s (Lemma last(a)). (M3): both sets of closed pairs are disjoint and lie in {H^i = 0}. (M4): if t_x > s then t'_x = s and tau_x^s(i) = s/(nq); the number of claims at y between t'_x and nq tau_y^s(j') is at most those of 5nq/R turns. All d_y have a fine or coarse mean. Correct.

**Prop. rows.** All hypotheses of [R, Definition approx] were compared: (R1), 0 <= G, H <= 1, <E_t> <= 1, (R2_e) with <eta> <= coarse+fine for *every* row a not in B and for the row of x, (R3_e) with e-bar = 0 (the row of the partner K not in B, up to the cell j-1, with its own eta), (R4_e) with e-bar = 0. The proof works for all levels, also when y > 9/10 or y is close to 0, because [R, Theorem all] has no restriction besides e <= 10^-14 w^2. w-bar >= w_0/3 is used only there. For the pair both (M4) for v (up to the cell i) and for v' = u(y) (up to R_1) are needed; the second one holds because y is not in Phi_s. If x itself occurs as a partner, its tuple is u(x) and not v; [R] asks only that each (E_t, G_t) is the last state of *some* row, so this is allowed.

**Lemma short.** The exceptional y: 20 nu n/eps_0 + rho_0 n + CL^2 q + C rho_0 n <= C kappa n L^-6 <= m_*/2 for large L. mu >= 2.94*10^-6 w_0 - 10^-7 w_0. The induction uses the lists of rounds that are finished at a time <= r.

**Theorem mid.** The later one of the two treatments: at its start the pair was open and w_a >= w_t >= w_0, so if mu_a < 2*10^-6 w_0 it was on the list and is closed at t. S grows by at most 2 eps_0, h by at most eps_0/2. So a pair that becomes bad *between* treatments has still mu >= 1.7*10^-6 w_0.

**Order of the constants.** w_0; C_1, R; eps_2, xi, e_1, eps_0; K_1; K_0; n_0. Coarse errors: C'(1/C_1 + C_1^3/R) with absolute C' (I followed the constants through sigma_1..sigma_4); fine errors are multiplied by functions of C_1, R only (e^{3C_1^2}, R_1^2, C_1). No circle.

## 4. Part B: the common step (K1) in place of (M3), and Prop. together

(K1): the same Theta, N_{t+1}(k) in place of N^r_{t+1}(k) (a larger set, so more is claimed and (b) becomes stronger), ell = kappa q/L^12, last step.

| Place in [M] | with ell = kappa q/L^6 | with ell = kappa q/L^12 |
|---|---|---|
| Gamma <= ell | Gamma <= 11 L^7/kappa, kappa^2 q >= 11 L^13 | Gamma <= 11 L^13/kappa, kappa^2 q >= 11 L^25 |
| alpha^3 2q <= ell, alpha = C kappa/L | kappa^2 <= c L^-3 | kappa^2 <= c L^-9 |
| cost of (M3) | 2 alpha 50 qL | the same; #U <= alpha #P comes from [K, Lemma sets], which needs only (hyp) and tests |
| mflag, V-down of the hits | 3n+1.5 n Theta | the same |
| mflag, terms ell q, ell n q | <= C kappa n L^-6 | smaller |
| (serv), V-down | C L^9 kappa^-2 | C L^15 kappa^-2 |
| (serv), error <= n/L | kappa^2 q >= C L^11 | kappa^2 q >= C L^17 |
| last (c), (d), error ell q | o(n) | smaller |

- **e_1.** [K]'s w_0 does not depend on e_1. [M] chooses e_1 after w_0, C_1, R, eps_2, xi, and only upper bounds for e_1 occur in both texts. So one e_1 is possible. The types and the rule are then the same.
- **K_1** is a lower bound in both texts, chosen after e_1.
- **Claims.** (M1), (M2) <= kappa q/10; (K2), (K3) <= kappa q/L; (K1) <= kappa q/8. Together <= kappa q.
- **(cal).** [F, Cor use] implies [M, (cal)]: in (c) the error CL(Lambda+V) plays becomes (n/q)CL(Lambda+V) <= CLq(Lambda+V). The weights of the two families are shared; this costs a factor 2 inside a logarithm.
- **(hyp), S, mu, levels, f_t, g_t, t*** are the same; [K] has the extra condition of W5. [K] has q = ceil(sqrt((2+kappa)n)), which is inside 2n <= q^2 <= 2.1n.
- **Circularity.** Both theorems assume (hyp) only for t < t* and conclude at all t <= t*, neither uses the other one. The union of the ranges w <= w_0 and w >= w_0 is everything.
- **together.** t* exists (time 0 has the properties, the game is finite). At t* both theorems give mu > 0, and [K] gives levels <= 1 - sqrt(kappa)/2 < 1. So the threats of turn t* are S q <= q pairs, and f_{t*} >= 0 is an integer. If fewer than f_{t*} pairs are left, all pairs are claimed and Maker has no triangle. Otherwise t*+1 has the properties, or the other claims have finished the board (W4). (1+kappa)q <= sqrt(2n) + C kappa sqrt(n), kappa sqrt(n) = L^{K_0} n^{1/4}; the integer part costs nothing, as q is an integer. kappa^2 q >= L^{K_0} holds with this kappa. n < n_0 is absorbed in C.

## 5. Part C: smallest conditions in [M]

| Place | needs | K_0 |
|---|---|---|
| Gamma <= ell | kappa^2 q >= 11 L^13 (common step: 11 L^25) | 14 (26) |
| mflag (F1): L^2 q/rho_0 <= m_* | kappa^2 q >= C L^13 | 14 ([M] takes 15) |
| mflag (F2), (F3): Lq Lambda/n <= m_* | kappa^2 q >= C L^13 | 14 |
| (serv) | kappa^2 q >= C L^11 (common step: C L^17) | 12 (18) |
| mflag (F3): L^2 q <= m_* | kappa q >= C L^7 | - |
| short: L^2 q <= kappa n L^-6 | kappa q >= C L^8 | - |
| 5b_0 <= kappa q/10 | kappa q >= C | - |
| fast, partners(a): #A/b_0 <= eps_0 q | L^5 >= C, no kappa | - |
| change: growth per round | L^3 >= C, no kappa | - |
| slow: n/rho_0 <= Lambda | L >= C, no kappa | - |
| errors L^2 q, ell q against n | q >= C L^2, kappa <= c L | - |

So three independent places need kappa^2 q >= polylog: the loads (Gamma <= ell and (serv)), the number of flagged vertices from (F1), and the one from the Lambda bits of the slow system. No place needs a higher power of 1/kappa than 2 with one power of q. An exponent below 1/4 would need a new idea at all three places (and in the corner).
`powers.py` recomputes the table; `powers.log`.

## 6. Part D: programs (one core, each run below 2 minutes)

| Program, log | What | Result |
|---|---|---|
| `mono_check.py` | 60 real games, n 35-80: lip, mono, reached cells from tau^{t*}, S <= S^fr + new plays, (thr) for T >= s with s far back | no violation; 17 of 180 cases show that K' cannot be replaced by K |
| `steps_check.py cup / load` | cup game; load (b), (c) in toy games | no violation. With claims after the load step loads do reach many times ell; the runs have different parameters, so this only illustrates M1 |
| `steps_check.py freeze` | 5 toy games with (M1), (M2) and random flags: (frozen), partners(a) | no violation. Its `fast` and `change` lines are nearly vacuous; see the next program |
| `fast_check.py` | 300 adversarial runs for Lemma fast, 293 non-vacuous | no violation, largest ratio to the bound .80 |
| `slow_check.py` | Lemma slow literally, 4 toy games, n about 26, R = 2 | potential decreases at least as claimed in all 2398 steps, u_{j-1} in K'_{r_j}, replay from the parameter alone identical; violations of (S1') were only searched heuristically |
| `rows_algebra_copy.py` (copy of the earlier check, new seeds) and the earlier `board_check.py`; `rows_and_board.log` | (ord), (Glow), (chg), (R2_e)-(R4_e) on random systems; inclusions on boards | no violation |
| `powers.py` | powers of kappa, q, L | Sections 4, 5 |

These programs test combinatorial and algebraic steps. The sizes at which the theorem says something (constants of the order 1/w_0^2, L^26) are far out of reach, so no program tests the theorem.

## 7. Not checked

- [R, Theorem all] and what it rests on in [P] (Proposition A:cert, its computer step): used as given. I compared only the hypotheses.
- [Q, Theorem cal] and [Q, Prop pair]: read again, not checked from scratch; there is an earlier check of them.
- The proofs in [F] and [K] apart from the parts named in Section 4 ([K]: Section 1, steps, Lemmas count and load, the end). Another agent checks them. I looked at the first page of its report only after my derivations were finished; it agrees with M2, W4, W5 and W6.
- That every fine error is small for concrete constants; only the order of the choice was checked.
