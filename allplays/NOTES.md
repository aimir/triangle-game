# Model P against every Maker schedule

> **Correction: rule N is beaten.** The five-play plan `sched_win.txt` gives S = 1.33 against rule N with exact levelling at beta = 2.0001, 2.02 and 2.05, at all steps from .01 to .0006 (`trace.cpp`, end of `runs_exact.txt`; NUMERICAL, but with a wide margin and all vertices below their curves). Everything below that calls rule N unbeaten, or .81 a plateau, is out of date: those searches did not allow types lighter than about 1.5e-4, and the plan needs two types of mass 1e-7. The plan: a hub set of mass .1 is joined to the bulk; two small sets B1, B2 (mass .001) are joined to the hub and reach level .68 as the *lower* ends, so they get no claims of their own once forced claims have closed their other pairs; plays inside the bulk close the bulk to everything; then a tiny star on B1 and one on B2, both to level .67. The stars look safe (few open pairs), so rule N gives them nothing, and the pairs star-B stay fully open. This beats the rule, not every Breaker: claims on the pairs star-B would close them at once. Theorem 1, the corollary and Proposition 1 are not affected.

Every statement is marked PROVED, NUMERICAL or HEURISTIC. Notation as in `../smallcase/NOTES.md`; level of a type v = sum_k m_k d_vk, zeta = sqrt(1 - 2/beta). The goal was a rule that keeps S <= 1 - eta(beta) at all open pairs for every beta > 2 against every schedule. **The goal is not reached.** What is reached:

| | statement | status |
|---|---|---|
| 1 | **Theorem 1.** For every beta > 2 there is a rule that keeps S <= 1 - eta(beta) against every schedule, as long as the types of level > 1/100 have total mass <= 1e-5. | PROVED (`small_heavy.tex`), constants checked in exact arithmetic (`constants.py`) |
| 2 | **Corollary.** If every play touches a fixed set of mass <= 1e-5, Breaker is safe for ever, for every beta > 2. | PROVED (same file) |
| 3 | **Rule N ("need first")**, one rule without parameters, for all schedules and all masses: can always be carried out, keeps the open mass at each vertex below the curve of a single star, so all levels stay <= 1 - zeta. | PROVED (Proposition 1) |
| 4 | Rule N keeps S below 1 against all schedules, any masses. | NUMERICAL only: no failure found for its rate version. Not proved, see the warnings below |
| 5 | All other simple rules tried fail when several sets are large. | NUMERICAL: explicit schedules |

A second AI agent re-derived Theorem 1, the corollary and Proposition 1 step by step, found no gap, and recomputed (K1)-(K8) with its own exact-arithmetic script. No person has checked the proofs. All this is about model P; the step from P to the graph game is not touched.

## What Theorem 1 assumes and does not assume

* Not assumed: Breaker is told nothing. The number of types, all masses and the order of plays are free. Maker may split any type at any time, play inside the light part, take star centres from anywhere, join stars and hosts as he likes. In `../smallcase/smallactive.tex` a set of mass >= .925 had to be treated alike and never be played inside; that assumption is gone here.
* The price: the allowed mass is 1e-5 instead of .075. So Theorem 1 does **not** contain the older theorem. The number is not optimised (a floating-point scan of the same inequalities, `constants.py scan`, stops near 1.5e-5 for level 1/100; for the corollary alone near 2.4e-5). It comes from crude density bounds, not from a known attack.
* In words: Maker cannot win before he has raised mass 1e-5 to level 1/100. After that moment nothing is proved.

## Ideas that may carry further

* PROVED: exact account for a vertex v (formula (4) of the tex file). U_v is at most the curve of a single star, plus the claims that partners w of v spent elsewhere, minus what v gains when its *later* partners are already closed to w. So a partner w that has closed a share eps_w of its pairs may spend about r eps_w / beta of its claims elsewhere, and v still ends on the star curve. This pays for closing the pairs between two non-light types.
* PROVED: a late type that uses a fixed share (.8 of what is safe) to lower its largest F keeps the densities bounded.
* HEURISTIC: at beta = 2 the pure rule (all claims on the played pair) has further tight or losing plans besides the single star, for example a complete bipartite play followed by stars on both sides. In these plans third parties force claims, which gives slack at the vertices. Rule N turns exactly this slack into levelling.

## Numerical results

Random restarts and hill climbing over all schedules; the value is the smallest over steps h, h/2, h/4; h/8 is printed too. beta = 2.005 unless said; a single star gives 1 - zeta = .950. The simulator is ordinary floating point.

**All masses** (`runs_general.txt`, `runs_first.txt`)

| rule | code | largest S found |
|---|---|---|
| pure | 1 | 1.31 |
| ledger rules: divert what an edge can spare, three targets | 20, 421, 423 | 1.50 each |
| only the higher end diverts, targets restricted | 3010, 3020 | 1.50, 1.35 |
| need first, rest to the largest S / to a potential sum W/(1-S)^2 | 4001, 4004 | 1.46, 1.25 |
| levelling without need | 4030 | 1.48 |
| need first plus a closing phase | 5020 | 1.50 |
| **need first, rest to the largest F (rule N, state version)** | 4020 | .926 - .953 at h/4, .917 - .943 at h/8, up to 6 types; hosts and stars on hosts (up to 5 + 2 + 8 types): .949 - .952 at h/4, .944 - .945 at h/8. beta 2.02: .900 - .903 (star .9005) |

The rules that fail do so within one minute, most within seconds, with the same search settings. At the coarse step .005 rule N once showed 1.28; this disappears at finer steps (see the next test).

**Class of Theorem 1, with larger numbers than proved** (mass of level > .05 at most .08; `runs_small.txt`). Rule W is the rule of the theorem with practical parameters, not the proved ones.

| rule | random search, S | layered attack, r |
|---|---|---|
| W (6000) | .925 - .930 (beta 2.002: .955, star .968) | .16, .17 |
| W without the closing phase (6001) | .925 | **1.40 at all steps: fails** |
| W without levelling (6002) | .934 | .42 - .49 |
| pure (1) | 1.00 (h/4), .99 (h/8) | 1.34 (h/4), .78 (h/8) |

The layered attack (`layer.cpp`): a set A is joined to layers of the bulk with chosen densities, a tiny v sits on A, a star u plays the layers one after the other so that rho_uA stays just above 0. r = (S - x)/(1 - x), x the larger level; r >= 1 means S >= 1. beta = 2.0002. The random search alone does not see that the closing phase is needed; the layered attack does. So a rule that only survives the random search has not been tested hard.

**Known dangerous schedules** (`replay.txt`, steps to .000625): two-star schedule .875 (N), .890 (W); host plan .76 - .81 at the finest step (N; up to .85 at others), .79 (W); H first, then stars: at most .936 for both.

**A sharper test of rule N** (`runs_ratio.txt`, beta 2.0001): the ratio 1-(1-S)/(1-x), x the larger level of the pair; a plain star gives 0, S = 1 gives 1. A bound below 1 for all plays would prove the full statement, because x <= 1-zeta is proved.

Rule N was run in two versions. In the continuous model they are the same rule. *State version* (4020): the lower end claims what brings its open mass back to the curve. *Rate version* (4040): it claims at most the need of the present play and never repays old errors.

* **The state version fails in the simulator** when a star is light compared with the step: `sched_s2.txt` (star mass .0005) gives S = 1.04 for steps .01 to .00125 and .93 from .000625 on; climbing with fine steps finds star mass .0002 with S = 1.09 at steps .000625 and .0003, .97 at .00016.
* **The rate version** gives .875 - .931 on `sched_s2.txt` at all steps, and no such failure was found with the settings that broke the state version. Largest ratio .74 (.740, .744, .741, .743 at the four steps), other searches .70. Random search at beta 2.005: 0.9499 at h/4, 0.9435 at h/8 (star .950). Layered attack: .55.
* The largest ratio grew with the search effort (.55, .67, .70, .74). That it stays below 1 for all plays is a guess.
* At beta 2.0001 some coarse runs show levels up to 1.5 and S up to 1.5, with both versions (`sched_s1`, `sched_s6`, `sched_s8`). Proposition 1 excludes this in the exact model, and it disappears at steps .000625 or finer: the reserve at the end of a star is only 1e-4 there.

## Warnings about rule N

* It is not proved to be safe. Survival in a search is all there is. Most of the searches above (`runs_general.txt`, `runs_first.txt`) used the state version.
* It is sensitive to errors. My explanation (HEURISTIC, but it predicted the repair): at coarse steps the open mass at the bulk vertices lies above its curve by about the step size; a very light star can never repay this debt, spends all its claims on the played pairs, and the rule acts like the pure rule, which loses. In the graph game a star can be one vertex, so only the rate version makes sense there. For a proof this means that the bound U_v <= g(x_v) alone cannot be enough; one has to use where the claims go.
* A natural closed form, S <= x_u + x_v - 1 + sqrt((1-x_u)^2 + (1-x_v)^2) (the value for two disjoint stars), is **false** for rule N: exceeded by up to .10 (NUMERICAL, state version, beta 2.0001, output not kept).
* HEURISTIC: a hand calculation suggested a win against rule N: a set A of mass alpha at level about 1/2, a tiny v on A, a star u with rho_uA just above 0, S = 1 - theta + .56 alpha. In the simulator it does not work: levelling at A leaves slack at the bulk vertices, and then u can lower F_uA cheaply. Climbing from this design gives ratio .69 (`sched_d3.txt`), with an extra set that takes up slack .38 (`sched_d1.txt`), both with the state version. Against the pure rule the same attack wins.

## Rule N with exact levelling (code 4050), added by a second AI agent

The text of rule N says that the largest F at the higher end are lowered *together*. Codes 4020 and 4040 spend a whole step on one of them; when types are tiny this overshoots and gives a different rule. Code 4050 does it exactly (water filling). All numbers below: `runs_exact.txt`, beta = 2.0001, NUMERICAL.

* **The largest ratio is now .81** (four climbs with `climb.cpp`, 25 minutes each, may split types: .813, .784, .809, .814), the same at all steps from .005 to .0003. So .74 above was not the limit. Two further climbs of 45 minutes from the best plans, with up to 10 and 13 types, only moved it from .8137 to .8143 and from .8128 to .8135, with the same kind of state. This looks like a plateau near .815 for plans of this shape. All six climbs started from the same plan or its descendants, so other shapes are not excluded. Whether the ratio stays below 1 is open.
* Longer climbs with code 4040 reached .79, but that plan has ratio .19 with exact levelling (`sched_b1.txt`): it uses the overshoot. Values of 4020/4040 with tiny types say little about rule N.
* **All of the best plans end in the same kind of state** (`peak.cpp`): the pair is a pair u, u' of two vertices of the *same* tiny type, level x = .46, joined to a set B of mass b = .42 with F_uB = .97 to .99 still almost 1, and K_uu = x^2/b = 1/2, exactly where the pair u, u' would be closed by force. The open mass at u is on the star curve. All other pairs at u are closed.
* PROVED (Cauchy-Schwarz): for an open pair of this kind S_uu = 2 sum_k m_k d_uk F_uk <= 2 sqrt(sum_k m_k F_uk / beta). So S = 1 needs sum_k m_k F_uk >= beta/4, level >= 1/2 and, as U_u <= (1-x)^2, that forced claims have closed about half of the pairs between u and its own neighbours.
* A hand-made attack with two different tiny stars on nearly full partner sets (`twostar_attack.cpp`) fails: S = .09. Pairs that third parties close by force give the lower ends slack, rule N spends it on levelling, and F at the partner sets is small when the tiny stars start.

## Next obstacle

After mass 1e-5 has reached level 1/100, the open question is about pairs of two high vertices when neither has small mass. Theorem 1 pays for closing such pairs out of the bulk partners; with large masses there is no bulk to pay (rule 5020, which adds this closing phase to rule N, loses with 4 types). Rule N does not close such pairs but levels, and seems to profit from slack created by third parties. A proof needs a quantitative statement of this kind: *if S_uv is near 1, then the partners of u or v had slack, and this slack was spent on lowering F at u or v.* I do not have it.

## Files and commands

* `small_heavy.tex`: proofs. `python3 constants.py > constants.txt`: exact check of the constants.
* `asim.h`: simulator and all rules (basic part from `../smallcase/psim.h`). `gs.cpp`: search over all schedules. `hs.cpp`: same with structured starts (hosts, stars on hosts, blocks). `layer.cpp`: layered attack. `replay.cpp`: fixed schedules. `refine.cpp`: one schedule from a file (`sched_*.txt`) at finer and finer steps, and climbing from it.
* `bash runs.sh <directory for binaries> 1` writes `runs_general.txt`, with `2` it writes `runs_small.txt` and `replay.txt`. Every result line stands under the exact command. The searches are limited by time, so numbers change a little from machine to machine.
* `climb.cpp`: climbing that may split types; `peak.cpp`: prints the state at the largest ratio; `twostar_attack.cpp`: hand-made plan; `sched_c1.txt`, `sched_c4.txt`, `sched_b1.txt`: schedules; output in `runs_exact.txt`.
* `runs_first.txt`: an earlier, longer batch for rule N. `runs_ratio.txt`: the ratio search; these commands were run by hand, binaries compiled as in `runs.sh`.
