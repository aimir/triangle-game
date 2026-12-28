# Statement (Q) for model P: a rule with exact thresholds; rules M and L

(Q): is there a Breaker rule that keeps S <= 1 - eta(beta) at all open pairs for every beta > 2 against every schedule? **(Q) stays open.** Labels: PROVED (hand proof in `rulem.tex`; re-derived completely by a second AI agent, which found no gap; no person has checked it), NUMERICAL (floating point, finite steps), HEURISTIC. Model P only; notation of `../rulen/rulen.tex`; zeta = sqrt(1-2/beta), g(x) = 1 - beta x + beta x^2/2, q_u = largest open F(u,k), level x_u.

## Results

| | statement | status |
|---|---|---|
| 1 | **Rule top**: all free claims of a play go to the end of higher level ("designated") and lower its largest F together. No parameters, no needs. Split x_u = a_u + p_u: growth as designated end (active), growth as the other end (passive). If at all times every type has **level <= p** or **passive part <= eps**, then S <= max(2p, 1-3s/8) < 1, s^2 = zeta^2-2eps+eps^2. All masses, any number of types. | PROVED (Theorem 2) for 2 < beta <= 3, 0 < p < 1/2, eps <= 1/20, s >= 2 beta eps, (1-2p)s >= beta eps. Example: eps = (1-2p) zeta^2/12 |
| 2 | The bound 1/2 is exact for rule top: for 2 <= beta < 8/3 and 1/2 < p < 1-zeta four plays give S >= 2p - eps', one type is purely active, all others have level <= p. | PROVED (Prop. 4) |
| 3 | The passive bound is exact to first order: with passive part (1+tau) zeta^2/2 of one type u, three plays (R x C, u x R, u x C) win for beta near 2; with (1-tau) zeta^2/2 item 1 applies. | PROVED (Prop. 5) |
| 4 | **Rule L(pi)**: as rule M(pi), but an end w only needs U_w <= g(L_w), L_w = max T_w(k) over open k, instead of U_w <= g(x_w). Always possible, gives T_w(k) <= 1-zeta at open pairs. | PROVED (Prop. 7). No bound for S |
| 5 | S_uv <= min(L_u, x_u q_v) + min(L_v, x_v q_u). One end with q_v+L_v <= 1 gives S <= 1-(1-x_u)q_v. | PROVED (Lemma 8) |
| 6 | M(.2), M(.4), M(.6) and L(0) to L(.5) were not beaten, but reach much larger S than earlier searches showed (below). | NUMERICAL |

Item 1 in words: to beat this rule Maker must raise some type above every p < 1/2 although it got more than about zeta^2/12 (1-2p) of its level while its partner was the higher one. Item 1 does **not** imply the theorems of `../smallcase`, `../allplays` and is not implied by them (they bound masses, this bounds levels). It is not a solution of (Q): its hypothesis restricts Maker, and items 2, 3 show that rule top loses without it.

**Proof idea of item 1.** For a type u, R_u = sum m_k rho_uk. In active plays -d(q_u R_u) >= beta(1-T_u(v)) da_u, so q_u R_u <= (1-a_u)^2 roughly. Then q_u <= 1-a_u is kept: at equality R_u <= 1-a_u, and the free share is larger than R_u/beta if the partner has level < 1/2 or obeys the same bound. Then S <= a+b-2ab, or a+p(1-a), or 2p.

**Second implementation:** `top_indep.cpp/.txt`, written from the definitions by the second agent. About 200000 random schedules that obey the hypothesis: q <= 1-a up to rounding, S below the bound. The plans of Prop. 4 and 5 win there as claimed, and the plan of Prop. 5 with half the critical passive part does not.

## Numerical results

Files: `fast.h` (simulator), `gen.cpp` (search over schedules for two tiny types u, v that are not mirror images, masses down to 1e-7, up to 14 types), `cmp.cpp`/`cmp.txt` (comparison with `../rulen/rsim.h`), `trace.cpp`, `replay.sh`/`replay.txt` (all stored schedules at two step sizes), `check_top.cpp`/`check_top.txt`, `runs.txt` (**all search commands and outputs**), `sched/`.

*Controls* (rule N, beta 2.02, random starts): S = 1.200 (the cap) after 40 s; 1.156 with another seed; ratio run 1.0235, S = 1.01. The first two use this simulator's way of sharing a need between simultaneous plays; the older simulator gives .85 and .58 on these schedules, but 1.018 on the third. Two ratio runs of 95-100 s and one S run found only wins that vanish at fine steps. So **a run without a win is weak evidence**.

*Rule top*: 6 x (5000 or 20000) random schedules that obey the hypothesis: q-(1-a) exceeds 0 by exactly one step size, S stays .08 or more below the bound.

*Ratio* = (S-xm)/(1-xm), xm = larger level; 0 = plain star, 1 = win. Values at H/32:

| rule | beta | largest S (levels) | ratio, 1-xm >= .25 |
|---|---|---|---|
| M(.2) | 2.002 | .894 (.56,.60) | .74 |
| M(.4) | 2.002 | .873-.882 (.64,.43) | .67 |
| M(.6) | 2.002 / 2.02 | .878 / .787 | .73 / .58 |
| L(0) | 2.02 | .746 | .52 |
| L(.1) | 2.02 | .736 | .49 |
| **L(.2)** | 2.02 | **.824** (.53,.58), .801 (.59,.60) | **.58** |
| L(.2) | 2.002 / 2.2 | .774 / .525 | .576 / .356 |
| L(.3) / L(.5) | 2.002 / 2.02 | .746 / .786 | .55 / .58 |

The value .43 for L(.2) reported in an early note came from a 50 s run with 10 types; 100 s with 12 types gives .576. L(.2) is better than M(.2); for pair share .4 the two are about equal (.53, .54 at beta 2.02). No limit is visible.

## Failed ideas

* NUMERICAL: S_uw + phi(I_uw) <= 1, phi(I) = sqrt(zeta^2+2I/beta), I_uw = sum m_k F_uk F_wk (closed pairs left out). False at beta 2.01 for M(.4) and L(.2): 1.07-1.10 with F rho at one or both ends, 1.20 with F, at S between .30 and .62, stable at fine steps. Steering claims at the largest value of this sum does not keep it below 1 and gives the same ratio as plain L. Exact reason: (1-S_uw)^2 - phi^2 changes by 2 F_wk (S_uw - S_uk) dx_u in a play (u,k) with pair claims.
* NUMERICAL: q_u <= c(1-x_u) or c(1-L_u) with c < 2 (it would settle (Q)). False for every rule tried, also for a rule that spends claims exactly for it (rule 9): factors 3 to 10. Reason: u plays a star R of level near 1 whose neighbours are open to u; then the free share is near 0 and u rises to level about 1/2 with q_u = 1. Harmless by itself, since T_u(v) <= x_u q_R is small.
* NUMERICAL: these variants lose at beta 2.02: rule L(.2) that closes pairs to high partners first (TG=2, S 1.034); levelling at the end of larger L without needs (rule 7, S 1.105) and with them (rule 6, S 1.08); rule 9 in two of four settings.
* HEURISTIC (short argument, not in the tex file): "all claims to the end of smaller mass" loses to the plan of Prop. 4 with A split into types smaller than u, and R into types smaller than those.
* HEURISTIC: q_v + sum m_k d_vk q_k <= 1 fails at first order for two small sets X x Y, for every rule that keeps U <= g.
* NUMERICAL: "closed stars" (R on almost everything except Phi, then u, v in Phi play R1, R2) gives nothing against M or L: R gets levelled, since forced claims by others leave the bulk slack.
* HEURISTIC, one tiny star v that spends everything at v, beta = 2, environment K of level z with F_KK = kappa, N(K) open to v: it wins iff z > 1/2 and kappa > 4z(1-z). Only this one-star case of the "tiny stars in an environment" question was solved; the pair case is open.

## Serving the end that has more unserved level: two of four variants lose (added by the second AI agent)

Idea: the plans of Prop. 4 and 5 raise a set while the claims go to the other end. So choose the designated end by a debt and keep the needs of `../rulen` for both ends. Debts tried (codes in `debt/fast.h`, a copy of `fast.h`): 20 unserved level p, 21 level times q, 23 p times q, 24 p/(1-x). On the nine plans of `sched/` that were replayed all four keep S below .85. Searches from random starts at beta 2.02 (15 to 100 seconds, `debt/win_rule*.txt`, replayed at finer steps in `debt/replay.txt`; run with `trace` compiled against `debt/fast.h`, e.g. `trace 2.02 21 0 .0005 win_rule21.txt`). NUMERICAL:

| rule | largest S in the search, coarse steps | the same plan at step .0005 | |
|---|---|---|---|
| 21, level times q | 1.18 | 1.19 | **loses** |
| 24, p/(1-x) | 1.16 | 1.06 | **loses** |
| 20, p | 1.05 | .98 | not beaten, almost |
| 23, p times q | 1.10 | .89 | not beaten; the win was a step error |

(An earlier version of this section said that all four lose. That was wrong for 20 and 23; the file names `win_rule20`, `win_rule23` are left as they were.)
Rules M and L, which give both ends a share all the time, keep S at .71 on the plan that beats rule 21. HEURISTIC: serving one end at a time looks worse than serving both, but only two variants are really refuted.

HEURISTIC, algebra that may help: if q_u <= min(1, 2(1-x_u)) held for all types, then S_uv <= x_u q_v + x_v q_u <= 1 for all pairs, since 2(x+y-2xy) = 1-(1-2x)(1-2y). The constant 2 cannot be larger. The inequality itself is false for all rules tried (see above), so x has to be replaced by something that counts only partners that are still open.

## Long searches against rule L (added by the second AI agent)

Two runs of `gen` of 45 minutes each at beta 2.02 (NM=1 OBJ=1 RF=.25, Kmax 14; L(.2) seed 101, L(.1) seed 102; 10 restarts each, about 5 million evaluations). No win. NUMERICAL. Ratio (1 = Maker wins) and S of the best plan at different steps (`long/steps.cpp`, plans in `long/`):

| step | L(.2) ratio | S | L(.1) ratio | S |
|---|---|---|---|---|
| .02 | .60 | .82 | .83 | .94 |
| .01 | .64 | .84 | .71 | .90 |
| .0025 | .45 | .75 | .59 | .87 |
| .000625 | .48 | .76 | .41 | .78 |

So the search, which looks at three coarse steps, mostly found plans that use the coarse steps. In the limit of small steps they are not better than the older plan for L(.2) (ratio .58, S .82). The values for L(.1) have not settled. For later searches: take the objective at a step of .0025 or less, although this is about 16 times slower.

## Next obstacle

Two effects must be handled by one rule. (a) Passive level is not free: a type that gets level p passively and then acts as a star needs claims early (Prop. 5); needs do this. (b) Claims at a large set A are wasted if a tiny u is played on it (Prop. 4); then u must be served, not A. Rule top fails at both, rule N at (b). L and M serve both ends and are not beaten. For them there is no known quantity of a single vertex that stays bounded: q_u can be 1 at level 1/2, so a proof has to use where u's level came from (T_u(v) through partners with small q).

## Weak points, for a referee

1. Step 2 of the proof of Theorem 2: the first-violation argument for all types at once, and Case 2 (both ends under the passive bound), where b <= a+eps uses that the designated end has the higher level.
2. Lemma 1 for u = v (half of the growth counts as active) and the use of R_u, which counts pairs with F = 0 as well.
3. Prop. 5, play 3: the pair u x C must not close; the o(1) terms need mu << r << 1.
4. All masses and the type structure are known to Breaker in P. Nothing here is transferred to the graph game.
