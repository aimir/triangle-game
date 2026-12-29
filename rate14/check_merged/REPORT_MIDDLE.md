# Check of Section 7 (the middle region) of `upper14.tex`, and of what it uses

Written by an AI agent that is not the author of the text. Checked file: `upper14_frozen.tex` in this folder
(890 lines, md5 `272209cc969ccc19fa9800b7d1d094b5`). Line numbers refer to it. The file `upper14.tex` was changed later in two
sentences (one in Section 1.1, one in Section 10.2, both about the lower bound); Section 7 and everything it uses are identical in both.
Sections 1-6 and 8-10 have their own report; here they are read only as far as Section 7 needs them.

## Verdict

**No SERIOUS and no MINOR finding. Six remarks on the WORDING.** I derived every step of Section 7 again, and also Proposition 15,
Lemma 12 and the other lemmas of Sections 3-6 in the form in which Section 7 uses them. The merge has not lost a hypothesis, and no
constant depends on a later one. If the quoted Theorem 5 of [R] is true, Theorem 3 follows, with `kappa^2 q >= L^26`; so the exponent
1/4 is not affected by anything in this section.

This is a check by reading and recomputing, not a formal proof. The computer step behind [R, Theorem 5] was not checked (see the end).
The programs test only the finite, combinatorial parts, on small boards. They cannot test the asymptotic estimates.

## Statements

| statement | place | result |
|---|---|---|
| Corollary 5 (a)-(c), as used in Section 7 | 3.3 | used correctly; derived again from (one) |
| Lemma 7 (services), Lemma 13 (a), (c) | 4.2, 5.3 | correct |
| Lemma 11 (edges between sets) | 5.1 | correct; its constant does not depend on K_1, as Lemma 12 needs |
| Lemma 12 (loads), new load step | 4.6, 5.2 | correct; no circular argument |
| Lemma 14 (fast partners) | 5.3 | correct |
| Proposition 15 (common neighbours) | 6 | correct; derived again completely |
| Lemma 16 (regular turns) | 7.1 | correct |
| Lemma 17, (strip), (lip) | 7.2 | correct |
| Lemma 18 (slow system), Lemma 19 | 7.3 | correct |
| Definition 20, Lemma 21 (flags) | 7.4 | correct; the hypotheses of Prop. 15 hold in (F3) |
| Lemma 22, Lemma 23 | 7.5 | correct |
| Proposition 24 (closings), (neighbours) | 7.6 | correct, with both corrections |
| quotation of [R, Def. 4, Thm 5], [P, 2.2] | 7.7 | agrees with the sources; two harmless omissions |
| Proposition 25 | 7.8 | correct; all hypotheses of the quoted theorem are verified |
| Lemma 26, proof of Theorem 3 | 7.9 | correct |

## Findings

SERIOUS: none. MINOR: none.

WORDING:

1. **Section 4.3, line 195, and Definition 20, line 460.** Breaker flags "at every checkpoint `s_l < t^*`". But `t^*` belongs to the
   analysis: whether `s_l < t^*` is decided only by the turn `s_l` itself. *Repair:* he flags at every checkpoint before which (hyp) has
   always been true; for the analysis `Fl_t` counts only the flags at checkpoints `s_l < t^*`. Nothing after `t^*` is used.
2. **Lemma 26, line 644.** "all statements of the last three sections" is left over from a text with other sections. Subsection 7.7
   lies in between and needs no induction. *Repair:* "all statements of Sections 7.5, 7.6 and 7.8".
3. **Section 7.1, line 388.** "Every test in this section vanishes for the types that are not regular." The test `F_T(x,k)` inside
   Proposition 15, which (F3) uses, does not vanish for them. This is harmless: there the free claims of all types occur on both sides,
   and only the selected ones enter `Q`. *Repair:* "Every test that is written down in this section".
4. **Two forms of the same bound.** When a vertex is relieved, a test of the type `|N(k) cap O^u(x)|/q` for ordered pairs falls by at most
   `6 Theta/q` in Lemma 21 (hits), but by at most `3 Theta/q` in Proposition 15. Both are true: the test for the unordered pair is the mean of the two
   ordered ones, so `3 Theta/q` is enough, and `6 Theta/q` is only generous. *Repair:* use `3 Theta/q` at both places, or add one sentence.
5. **Letters with several meanings.** `R` (number of cells), [R] (text), (R1)-(R4), `R_1`, `R_2` (numbers) next to (R2_delta); bold `w_s` at `s = 0`
   and the constant `w_0`; `s(x)` (Lemma 21) and `s(x,sigma)` (Section 7.5); `delta` (error of a row), `delta_1`, and `delta` for increments in Section 6; `zeta` as an
   integration variable (7.4-7.6) and as a level (7.7, 7.8). I found no place where this makes a statement false or ambiguous.
   *Repair:* a line in the table of notation is enough.
6. **Section 7.7, lines 586-598.** [R] states the theorem "for beta = 2, no surplus" and for levels `x >= y`; it has a second sentence about pairs outside of the
   corner, which is not quoted. The version here is symmetric and has the 2 built in, so it is the same statement. *Repair:* say this in half a sentence,
   so that a reader who compares the texts does not look for the missing `beta`.

## 1. Proposition 15 in Lemma 21 (F3)

**Hypotheses.** For `x` in `X` let `t_x <= s(x) < t^*` be the time in (F3), and `t_x = 0` for the other `x`.

- *Weights:* `pi(x,y) = 1[x in X, y in J_x, y != x]`, so `Pi = 1` and `pi(x,x) = 0`.
- *Selections:* `V` for regular types, empty otherwise. They are constant in time, so there is no turn in which a selection loses an element, and
  `D^sel` is the function of the regular free claims.
- *Bits:* `J_x` is a number in a list that is determined by the slow system and the times `tau`, so by (S3) all data have `C Lambda_*` bits, and
  `Lambda_* = n L^7/kappa >= nL`. For a single `x` one needs `X`, `J_x`, the set of the `y` with `x in J_y`, and the times `t_y`: `CnL` bits.
- *B:* `2Q = beta <D D> <= 2.01 C_1^2 <= 3 C_1^2`, because `D <= C_1` and all masses are `1/n`. So `B = 3 C_1^2/2` is allowed; it is at least 1 and depends on `C_1` only.
- *Precision:* Corollary 5 allows every constant `epsilon >= 4 e_1`. With `eps' = 8 e_1` one gets `e^{2(1-eps')Q} = Psi` exactly.
- *Conclusion:* the sum of `pi` is at most the sum of `|J_x|`. As `x` is not in `O(x)`, the condition `y != x` loses nothing. So `xi n |X|` is at most the error term.

**The error.** `L Lambda_*/n = L^8/kappa`; `L Theta = K_1 L^4/kappa`; `ell <= kappa q/L^12 + 1`; `1/kappa`; `L^2/sqrt(kappa)`. The first and the third are the largest.
Times `nq`, divided by `n`: `|X| <= C (L^8 q/kappa + kappa n/L^12)`, as stated. The two terms that are new in the merged form, `1/kappa` and `L^2/sqrt(kappa)`, do no harm.

**The proof of Proposition 15, derived again.**

1. `Upsilon` changes only in terms with `T < t_x`. If `pi_T = xk`, the pairs `xy`, `y in O(x) cap N(k)`, and `ky'`, `y' in O(k) cap N(x)`, are different threats. Replacing `O` by `O^u` costs at most
   `4 ell` elements of weight at most `2 Pi e^{2B}` for each end: `16 ell Pi e^{2B}` per turn, `C Pi ell nq` in all.
2. The test `Loss^u/(2 Pi e^{2B} q)` falls only at the at most `n` times `t_x`, and when a vertex is relieved. The second reason gives at most `(nq/2)(3 Theta/q)`. So the movement is at most `n + 2n Theta`, and the error is
   `C Pi q L (Lambda + n + n Theta)`.
3. For fixed `x` and `zeta` the second test has `CnL` bits and falls in at most `n + CLn` turns, so its error is `CL^2 n` plays. Multiplied by `Pi g_max`, summed over `x`, multiplied by `q/n`: `C Pi nq L^2/sqrt(kappa)`.
4. Main term: `(1-4e_1)^2 (q/n)^2 = (1-4e_1)^2 beta/n`.
5. Growth: `dQ <= C g_max/q <= 1/2`, and `e^z - 1 <= z + z^2` for `z = 2(1-eps')dQ <= 1` gives `2(1-eps')dQ + 4dQ^2`. The cut at `e^{2B}` only lowers the growth. The first two products give, over unordered pairs, exactly
   `(beta/2n)` times the sum of `dD(x,k) Gain(x,k)` over ordered pairs `(x,k)`. With `g_T f_T = n/q` and `sum f_T(x)^2 <= 2 f_T^2` the third product is at most a constant and the sum of `dQ^2` at most `C g_max^2`.
   Per turn this is `C Pi g_max^2`, in all `C Pi nq/kappa`.
6. The gain has the factor `1 - eps'`, the loss `(1-4e_1)^2 >= 1 - 8e_1 = 1 - eps'`. So the main terms cancel in the right direction.

`middle_pair_check.py` tests the deterministic inequalities of steps 1, 3 and 5 turn by turn on 60 small games: no violation in 1323 turns.
`middle_controls.sh` breaks one constant at a time; then the program does report violations.

## 2. The new load step, the powers, the calibration in plays

**Order and budget.** The step is the last one of the turn, one step for both regions. `5 b_0 <= kappa q/10`, `(4L+2) b_1 <= kappa q/L`, cap `kappa q/8`: together at most `kappa q/4`.
The sentence that nothing may be claimed after this step is needed and is respected everywhere.

**Lemma 12.** *Cost:* the relieved loads have together at most `4 ell Gamma + 2.2q <= 50qL` elements; Lemma 11 at time `t+1 <= t^*` gives `|X| <= rho |P|`, `rho = C kappa/(K_1 L)`, `C` independent of `K_1`; so the step needs at most
`100 C kappa q/K_1 <= kappa q/8` claims for large `K_1`, and the cap never stops Breaker before `t^*`. *Size:* the cups grow by at most `2.2q + kappa q/4 <= 5q` per round, so the contents are at most `5q(L+2)/Gamma <= ell`;
then `+ell` (start of the cup), `+Gamma <= 11 L^13/kappa <= ell` (pairs from other vertices), or the third set `2 rho^3 q <= ell`. Total at most `4 ell`. *(b)* holds for all of `N_{t+1}(k)`, so also for the regular and for the selected neighbours. *(c)* `n/ell`.
The induction uses only (hyp), the calibration and Lemmas 8 and 11, none of which uses the loads. `middle_load_check.py`: no violation in (b), (c) and in the accounting of the sizes (14 games, 944 turns).

**Powers, recomputed** (`middle_powers.py`; `ell = kappa q/L^12`, `Theta = K_1 L^3/kappa`, `nu = kappa L^-6`, `Lambda_* = nL^7/kappa`, `m = kappa n L^-5`):

| quantity | value | condition |
|---|---|---|
| `Gamma <= ell` | `11 L^13/kappa` | `kappa^2 q >= 11 L^25` |
| third set `2 rho^3 q <= ell` | `C kappa^3 q/L^3` | `kappa^2 <= c L^-9` |
| movement in (serv): `3 + (n/ell)(3 Theta/q)` | `C L^15/kappa^2` | |
| error there, times `q`, against `n/L` | `C L^16 q/kappa^2` | `kappa^2 q >= C L^17` |
| flagged by (F1): `L^2 q/nu` against `m` | `C L^8 q/kappa` | `kappa^2 q >= C L^13` |
| flagged by (F2), (F3): `Lq Lambda_*/n` against `m` | `C L^8 q/kappa` | `kappa^2 q >= C L^13` |
| (F2), (F3), the term `L Theta q` against `m` | `C L^4 q/kappa` | `kappa^2 q >= C L^9` |
| (F3), the term `ell q` against `m` | `C kappa n/L^12` | `L^7 >= C` |
| bits of the slow system, `n/nu + nL` | `nL^6/kappa + nL` | at most `Lambda_*` |
| Lemma 13(a): `M(L+4) <= eps_0` | `C L^-3` | large `n` |
| Lemmas 14, 22(a): `nu n/(eps_0 b_0) <= eps_0 q` | `C L^-5 q` | large `n` |
| Lemma 26, left-out vertices, against `m/2` | `C kappa n L^-6` | large `n`, `L^2 q <= kappa n L^-6` |

All powers in the text agree with these. In Section 7 and the lemmas it uses, the largest one is `L^25`, from `Gamma <= ell`; so `K_0 >= 26` is enough, and the four lines of the table in Section 10.1 that concern this region are right.
The remark there that `L^13` in the choice of `kappa` is enough is also right: `kappa = 2 L^13 n^{-1/4}` gives `kappa^2 q >= 4 sqrt(2) L^26`.

**One number `nu`.** It is the length of a stage divided by `nq`, and the share of exceptional vertices in (S1) and (F1). Every use needs only `nu n <= m/C`, `n/nu <= Lambda_*/C` and `L^2 q/nu <= m/C`; all hold.

**Errors in plays.** An error `CL(Lambda + mv)` in Corollary 5(c) is multiplied by `q` when plays are turned into closed pairs, and by `n/q <= q/2` when the free side is wanted. I checked the side on which the movement is paid at each use:
Lemma 16(b), (c); Lemma 21 (F2) (first (b) with the increases of `F`, then (c) with the decreases of `F'`), the hits, (rep); Lemma 23 (a)-(d). For regular plays `Pl(F) = q N(F(1-S))` is exact, because `f_t = q(1-S_t)`.

## 3. The two corrected slips in (neighbours)

- **`eps'` in place of `2 eps'`** (line 575). `e^{-(1-e)z} - e^{-z} = e^{-(1-e)z}(1 - e^{-ez}) <= e z e^{-(1-e)z} <= e/(2.718 (1-e)) <= e` for `e <= 1/2`. So `eps'` is correct; the true maximum is about `0.37 eps'` (also computed in `middle_pair_check.log`).
- **`6nq^2/R`** (line 573). The turns in question are at most `5nq/R + 1`, and in each at most `1.1q` pairs are closed: at most `5.5 nq^2/R + 1.1q <= 6nq^2/R`. Each pair is counted for its two ends `y`, with `D <= C_1` for both factors, so the mean of `d'`
  is at most `2 * 6 * C_1^2 q^2/(nR) <= 24.2 C_1^2/R`, which is coarse. The direction is also right: claims at `y` after `t'_x` only enlarge `q'(y)`, and the proof needs an upper bound for `q'(y) - <D D>`.

## 4. The quotation from [R] and [P]

Compared item by item with `rate38/robust.tex` (Definition 4, Theorem 5) and `polyrate/sqrt2_poly.tex`, Section 2.2: positive masses with sum 1, pieces, `E >= 0`, `0 <= G, H <= 1`, `H` nonincreasing, the last function, (R1), `rho`, the density of the free claims, (R2_delta), (R3_delta), (R4_delta),
the bounds `10^-14 w^2` and `10^-8 w`, the gain `6*10^-6 w`. The content is the same; only letters are changed (`e, e-bar` to `delta, delta-bar`; `t, s` to `zeta, zeta'`; `p, f` to `D, H`), and see WORDING 6. The numbers of the references are right.

**Hypotheses in the proof of Proposition 25.**

- *Space:* `V` has mass `2/beta < 1`, so `o` has positive mass. This is where the surplus is used.
- *Levels:* at most 1 by the factor `1 - delta_1`; `<E> <= 1` for the same reason.
- *(R1):* definition; a piece has the length `(1-delta_1) D^{ij}(k)/n`.
- *`G` constant in a piece:* true except at its first point, which the definition allows. *`H` nonincreasing:* (T1) and the order of the pieces.
- *Order of the plays, (ord):* two uses of (T3) and `tau_a(i) <= tau_a(i-1) + 2/R` give `4/R < 5/R`, so `j_1 - 1 <= j(z;j)`, and `2<E',E> <= beta q`. The factors are `2 * (2/beta) * (beta/2)^2 = beta`.
- *(R2_delta):* free claims `2 rho * beta/2 = beta rho`, hits `2 * (1/n) * (beta/2)`, sum over `k'` gives `beta H U`. With the definition of `err` this is the claim, with `eta` = positive parts of `err` + a coarse term. For flagged `z` and for `o` there are no plays and `E(z) = 0`, so `eta = 0` is right.
- *(R3_delta):* the partner `k` is not flagged; its row up to the cell `j-1` is such a sequence, and `G <= H^j <= H^{j-1}`. The integral is 0 by the definition of `G`. So `delta-bar = 0`.
- *(R4_delta):* the last states are lowered so that the integrand is 0. That this costs little needs (neighbours) for both rows, and both are available: `v'` in case (1), because `y` is not flagged, and `v` in case (1) or (2).
- *Size of the errors:* `w-bar >= w_0/3` and the choice of the constants in Section 7.1 give `delta <= 10^-14 w-bar^2`.
- If `x` is itself a partner in one of the rows, its tuple there is `u(x,.)` and not `v`. The definition does not forbid this.

`middle_rows_algebra.log` is a run of the older program `rate38/check_sections_8_and_9/rows_algebra.py` with new seeds: the algebra from tuples to rows has no violation.

## 5. Comparison with the earlier separate draft of this section

I compared Section 7 with the separate draft that I had checked before, by reading and with a program that undoes the renaming and lists all remaining differences. What remains is: changed names; the new `ell` and its powers; errors in plays; the two corrections of point 3; `(F3)` now through Proposition 15 of the same text;
an additional case `t^*` for the checkpoints; and explanations.

- *Lost hypotheses:* none. The induction hypothesis of Section 7.5 (all earlier lists of the kind "changes" are short) is stated, used in Lemma 22, and supplied in Lemma 26.
- *Restriction to reached cells:* still there (the sets `K'`), and needed: in 19 of 180 positions of real games the allowed cells at an early time are not allowed later (`middle_rows_check.log`).
- *Order of the constants:* `C_1`, `R`; then `eps_2, xi, e_1, eps_0`; then `K_1`; then `K_0`, `n_0`. Coarse errors contain only `C_1, R`. The constants `C_*` of the fine errors contain only `C_1, R`, also where the factor `e^{3 C_1^2}` occurs. `e_1` is chosen after `xi` (needed in Lemma 21, `C' e_1 <= xi/4`).
  `K_1` depends on the constant of Lemma 11, which does not contain `K_1`; and `K_1` occurs in Section 7 only in terms that are `o(1)` or in constants `C` that a power of `L` absorbs. No constant depends on a later one.
- *References:* every `\ref` and `\eqref` in the file has exactly one label, and those in Section 7 point to the statement that is meant.
- *Theorem 3 and Theorem 2* do not use each other. Section 7 uses the lists for the corner only through the budget of a turn.

## Programs

All in this folder; Python with numpy, one core, seconds to run. In all of them "no violation" means: on the small examples that were tried.

| program | what it tests | result |
|---|---|---|
| `middle_pair_check.py 1 60` | inequalities in the proof of Prop. 15, turn by turn | no violation, 60 games |
| `middle_load_check.py 3 14` | the step (Loads) as last step; Lemma 12 (b), (c), accounting in (a) | no violation, 14 games |
| `middle_controls.sh` | the two programs above with one wrong constant each | violation found in 6 of 6 |
| `middle_powers.py` | powers of `kappa`, `q`, `L` | agree with the text |
| `middle_rows_check.py 21 60` | Lemma 17, (lip), inclusions for Prop. 24 | no violation, 60 games |
| `middle_slow_check.py 11`, `12`, `13` | the construction in Lemma 18; replay from the parameter alone | potential falls as claimed, replay identical |
| `middle_fast_check.py 31 400` | Lemma 14 with three kinds of Makers | no violation in 392 relevant runs, largest ratio 0.80 |
| `rows_algebra.py 41 100`, `42 100` (in `rate38`) | algebra in the proof of Prop. 25 | no violation |

## What was not checked

- **[R, Theorem 5] and its computer step.** I compared the quotation with the source, not the proof. Theorem 3, and so the main theorem, depends on it.
- **Sections 8 and 9, and the lemmas for the corner**, except where Section 7 uses the same statement.
- **Concrete values of the constants.** They exist in the stated order; nobody has computed them. `n_0` is huge.
- **Independence.** I had checked the earlier draft of this section. A reader who has not seen it would be a more independent check.
- Nothing here is checked in a proof assistant.
