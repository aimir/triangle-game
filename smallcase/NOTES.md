# Smallest cases of model P: can Breaker keep S <= 1 - eta for every beta > 2?

Every statement is marked PROVED, NUMERICAL or HEURISTIC. Notation as in `../realgame/pfluid.h` (masses m, density d, open share W, F = survives free claims, threat T, S). zeta = sqrt(1 - 2/beta); one single star reaches S = 1 - zeta.

## Result in short

| case | status |
|---|---|
| (a) several stars on one bulk, **any masses** | PROVED for every beta > 2, `stars.tex`, theorem 1. Assumption: Breaker is told which set is the bulk (see gaps) |
| (b) H of **any mass** played inside first, then stars on H, B\H or both, **star mass small** (below some M0(H), not computed) | PROVED for every beta > 2, `stars.tex`, theorem 2 |
| (c) hosts raised on the bulk, stars raised on hosts, any depth, **total mass of hosts and stars <= .075** | PROVED for every beta > 2, `smallactive.tex`, up to floating-point rounding in the check of the constants |
| (a), (b), (c) mixed in any order, all special sets together <= .075, no knowledge assumed | same theorem |
| (c) with large hosts (the plan of `../excess/`: hosts .17 + .05), (b) with large H and large stars | **open**; NUMERICAL: no failure found |

No Maker schedule was found that wins above beta = 2 against every placement. Where a rule failed, the failure was checked or explained as one of that rule only.

## The ideas (all PROVED in the tex files)

1. W = F * rho with rho_ab = max(0, 1 - beta * sum_k m_k d_ak d_kb). Forced claims change only rho, free claims only F.
2. A rule that is safe at beta is safe at every larger beta (copy F). So only beta slightly above 2 matters.
3. If all free claims of the plays of v are at v, the open mass at v is at most (1 - X_v)^2, and X_v <= 1 - zeta. This may be done with weighted levels: an edge to u counts only with the weight max_k F_uk. When u spends its claims away from the bulk, this weight falls, and that pays the bulk vertices.
4. Rule G (small special sets): u first claims at the bulk (up to level .17), then lowers its largest F_uk, always all largest ones together.
5. Stars of any masses: if the bulk has mass b <= .335, a star puts .586 of its claims on its own bulk pairs and .414 on pairs inside the bulk, until the inside of the bulk is closed. If b >= .335, a star first closes its pairs to the other stars, then its bulk pairs. The two rules work for b < .343 and b >= .325, so they just overlap.

## Negative results

* "Each star spends only on its own bulk pairs" fails when the stars together are not small. NUMERICAL: star mass .5, beta 2.005, S = 1.135 at all steps from .005 to .000625.
* "First the pairs among the stars" fails when the bulk is small. NUMERICAL: b = .27, S = 1.134, at pairs inside the bulk; b = .20, S = 1.263.
* A threshold rule ("first claim pairs with S > c") is dangerous. NUMERICAL: rule G with c = .9 in front loses (S = 1.37 and 1.43) although rule G alone does not get above 1 - zeta.

* Rule G is not a rule for all masses. NUMERICAL: special mass .8 (bulk .2) gives S = 1.500 at all steps (`fail8.txt`). This is a failure of the rule only: on the same schedule the type-uniform rule stays at .57 and D' at .67, and the best placement for this known schedule (`treelp.py`, coarse steps) is about .18.

## Numerical checks

`runs.txt` (made by `runs.sh`, random starts, hill climbing, value = smallest of the steps h, h/2, h/4; h/8 also printed; h = .005 or .0025, so the finest steps are .000625 or less). All at beta = 2.005 (1 - zeta = .950) unless said.

| search | rule | largest S found, at steps from h to h/8 |
|---|---|---|
| (a), star mass .3, .5, .665 | FF (pairs among the stars first) | .909 - .936 |
| (a), star mass .665, .85, .95 | D' (share inside the bulk) | .59, .73, .84 - .86 |
| all plays, special mass .075 | G | .927 - .940 (beta 2.002: .937 - .953, star .968) |
| (b) H of mass .1 - .9, three stars of mass .004 or .04 | rule of theorem 2 | .841 - .932 |
| (b) H + stars .1, .3, .6 | G | .923 - .931 for .1; .3 and .6: .945 - .982 at the coarse step, .931 - .935 at the finest |
| (c) hosts + stars .1, .22, .4, .6 | G | .921 - .930 for .1; the others .929 - .934 at the finest step (one case 1.45 at step .005 only) |
| all plays, special mass .15, .22, .3, .5 | G | .941, .938, .946, .952 at the finest step, larger at coarse steps (up to 1.12) |
| all plays, special mass .8 | G | **1.500 at all steps: rule G fails** |
| controls: own pairs only, star mass .5 / FF at b = .27 and .20 / threshold .9 before G | | 1.135 / 1.134, 1.263 / 1.37, 1.43: failures found from random starts |
| threshold .95 before G | | no failure found (.938); the threshold is hardly reached, so this says little |

In the rows without a real failure the values stay below or go down to 1 - zeta when the step is refined. For G with special mass .5 the finest value .952 is not yet below .950: undecided.

* Known schedules (`replay.txt`): the two-star schedule that beats rule 1c (no. 6 of `../realgame/replay2.cpp`) gives S = .875 with rule G at step .000625. The original simulator still shows the failure of rule 1c, S = 3.59 at steps .005, .0025, .00125 (`ctrl1c.txt`). The host plan of `../excess/` with full host masses gives .645, H of mass .05, .2, .5 followed by stars gives .936 (rising towards .950).
* `compare.cpp`: the product form W = F * rho agrees with `pfluid.h` on 60 random schedules; largest difference in W .020, .017, .007 at steps .005, .0025, .00125.
* `treelp.py` finds Breaker's best placement against a fixed tree of plays (mixed integer LP). `treelp_test.py`: a large star J, and at each of four moments Maker may switch to a second star. Seven mass pairs, beta 2.02: optimum between .15 and .55, far below 1 - zeta = .90. Coarse steps only, so this is a hint, not a check.

## Second check

A second AI agent re-derived both tex files step by step and found no gap; no person has checked them. It also ran `constants.py` on finer grids (up to 400/2000/12000 cells, all conditions hold), recomputed (C6), (C7) with its own sampling (needed D = 1.651, assumed 1.7), and ran new random searches at beta = 2.005: rule G at mass .075 gives .939 at the finest step, FF at star mass .665 .918, D' .59, and the control "own bulk pairs only" at star mass .5 fails with 1.135.

## Correction

`treelp.py` treats everything after a closed pair as void, so Breaker can cancel later attacks by closing a cheap pair early. Maker could often still launch them. The values of `treelp.py` quoted above (.15 to .55, and .18 for the schedule on which rule G fails) are therefore too kind to Breaker. See `../attack/NOTES.md`, Section 2. The theorems and the forward simulations do not use this program.

## Gaps, stated plainly

* Theorems 1 and 2 of `stars.tex` assume more than their headings say: the star sets are fixed from the start and are never joined to each other. So Maker may not take a new star centre out of the part of the bulk that he has already played on (such a centre would start with density to the older stars). For total special mass <= .075 `smallactive.tex` does cover this.
* All three theorems let Maker treat the bulk as one block. In `smallactive.tex` a set of mass >= .925 must be treated alike throughout.

* Theorem 1 (a) assumes that Breaker knows which side of the first play is the bulk. If two sets X, Y that are both not small are played and nothing else, he cannot see it. Not covered.
* Theorem 2 (b): M0 is not explicit. Not covered: plays inside H after the first star play; star centres taken out of H; stars of non-small mass.
* The constant .075 is limited by the estimate of the densities among the special sets, not by a known attack.
* `constants.py` bounds everything from the safe side on grid cells, but in ordinary floating point. The smallest margins are .001 (bound t, value .019), .004 and .020; I did not use interval arithmetic.
* All this is about model P. The step from P to the real game is not touched here.
* HEURISTIC: rule G seems to work far beyond .075 (host mass .22 of the `../excess/` plan included), but searches of this size have missed failures before (`../realgame/NOTES.md`), and it does fail at .8. For large special sets some share of the claims must go inside the bulk, as in rule D'.

## Files

`smallactive.tex`, `stars.tex` proofs; `constants.py`, `constants.txt` check of the constants; `psim.h` simulator and rules; `gsearch.cpp`, `runs.sh`, `runs.txt` searches; `replay.cpp`, `replay.txt` fixed schedules; `fail8.cpp`, `fail8_lp.py`, `fail8.txt` failure of rule G at mass .8; `ctrl1c.sh`, `ctrl1c.txt` control with the old simulator; `compare.cpp`, `compare.txt` comparison of the two simulators; `treelp.py`, `treelp_test.py` LP.
