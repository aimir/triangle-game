# Rule N is beaten; a repaired family of rules

Labels: PROVED (hand proof in `rulen.tex`, re-derived completely by a second AI agent, which found no gap; no person has checked it), NUMERICAL (program output, floating point), HEURISTIC. Model P only; notation of `../allplays/small_heavy.tex`. zeta = sqrt(1-2/beta).

## Result

| | statement | status |
|---|---|---|
| 1 | **Rule N loses for every 2 <= beta < 16/7.** For every s < 2 - 2 sqrt2 zeta there is a schedule of five plays after which an open pair has S >= s. For beta -> 2 this tends to 2. | PROVED (`rulen.tex`, Theorem 1) |
| 2 | So no bound S <= 1 - kappa (1 - max level), and not even S <= 1, holds for rule N. | PROVED (corollary) |
| 3 | A whole family of rules keeps U_v <= g(x_v) (the only thing that was proved for rule N): the claims may be split between the pair, the pairs of u and the pairs of v, as long as each end gets its need. | PROVED (Proposition 2) |
| 4 | **Rule M(pi)**, a member of this family: share pi of the free claims on the played pair, the rest in equal parts to both ends, each end lowers its largest F together. Not beaten by the searches below. | NUMERICAL only. **No bound for S is proved for M.** |
| 5 | Average level <= 1/beta for every rule that spends its claims; a pair share pi bounds the density: d <= 1/(pi beta eta) if S <= 1-eta at the plays. | PROVED (Lemma 1) |

Statement (Q) for model P stays open. Theorem 1 and Proposition 1 of `../allplays/small_heavy.tex` are not affected.

## The plan against rule N

Types u, v (mass mu), A1, A2 (together a), R (mass r a little above (beta/2)(1-y)^2), Phi (small, never played), C (the rest). y slightly below 1 - sqrt2 zeta, and more than 1/2.

1. R x C until R has level y. R is a star; its F to everything is small but positive.
2. A x R until A has level almost y. A is the lower end. Its pairs to C are closed by force, so it has no need, and rule N spends nothing on A. A stays completely open to fresh vertices.
3. C x C until C is closed to everything.
4., 5. u x A1 and v x A2 up to level almost y. u and v have few open pairs, so they have no need. Rule N puts all claims on A, where they do not matter because u and v are tiny. The pairs u x A1 are never closed.

Result S_uv = x_u + x_v > 1, with F_uv = 1 and no common neighbour.

NUMERICAL confirmation (`plan5.txt`; masses in the commands): S_uv = 1.323 at beta 2.02 (steps 1000 and 16000 per play), 1.100 at beta 2.2, above 1.5 (cap) at 2.0001. `independent.py`, written from the definitions without the simulator, gives 1.3227 at 500 and 2000 steps, and all U_v below g(x_v). The same plan gives S < .002 against the pure rule and against M(.4): it beats rule N, not every rule.

`../allplays/sched_win.txt` is this plan with other masses. It is identical to a working file made during this job, so it should not be counted as an independent find.

**Why the earlier searches missed it.** The plan needs mu << a phi and a << r phi. The searches in `../allplays` did not allow masses below about 1.5e-4 (stated there) and climbed from one plan whose best states are twin pairs (ratio .81). With exact levelling and masses that are too large the same plan gives only S = .02 to .11 (NUMERICAL, `runs.txt`: mu = 1e-4, or a not small against phi). The rate version 4040 with whole steps (not exact levelling) gives only .33 on the plan, because it overshoots at tiny types.

**Twin pairs are not the worst case.** The dangerous pairs u, v have disjoint neighbourhoods. The Cauchy-Schwarz argument for twins gives nothing for them. I did not pursue an explicit twin bound for rule N, since the rule is dead.

## What the failure teaches

* The bound U_v <= g(x_v) for all v is far from enough. In the plan every vertex is well below its curve.
* A vertex at a high level that is open to fresh vertices with F near 1 is a danger even if it has very few open pairs. Two things must be prevented: a high *lower* end that is never levelled, and a pair that is played at small S without any claims on it.
* PROVED (Lemma 1b): a fixed share on the pair prevents the second.

## Rule M: numerical tests

Only M(.4) had the full set of tests; it was chosen among neighbours with similar values, not because it is known to be best. Codes in `rsim.h` (copy of `../allplays/asim.h` with new rules): 7ab0, b/10 = pair share pi, a = how the rest is divided (0 equal, 1 by level, 2 by open mass, 3 by largest F, 4 level times largest F, 5 only higher end, 6 only lower end). M(.4) = 7040.

*Disjoint pairs* (`pairs.cpp`): search from random starts for S_uv of two tiny vertices with mirror-image disjoint neighbourhoods. Both are simulated, up to 5 or 6 macro types.

| rule | beta | seconds, restarts | largest S_uv | at 32 times finer steps |
|---|---|---|---|---|
| **N (4050), positive control** | 2.02 | 90, 10 | **1.239** (2 of 10 restarts pass 1) | 1.237 |
| **N (4050), positive control** | 2.002 | 90, 3 | **1.246** | 1.243 |
| pure (1) | 2.02 | 36, 4 | .960 | .673 |
| M(0) 7000 | 2.02 | 36, 4 | .821 | .824 |
| M(.2) 7020 | 2.02 | 36, 4 | .691 | .690 |
| M(.3) 7030 | 2.02 | 36, 4 | .649 | .603 |
| M(.4) 7040 | 2.02 | 36, 4 | .649 | .652 |
| M(.5) 7050 | 2.02 | 36, 4 | .643 | .646 |
| 7130, 7230, 7430 | 2.02 | 36, 4 each | .772, .672, .649 | .638, .674, .624 |
| **M(.4) 7040** | 2.002 | 3 x 180, 6 each | .663, .672, .660 | .666, .656, .657 |

So the search that finds a win against rule N from random starts within 90 seconds levels off near .67 for M(.4), with three seeds agreeing. Longer climbs from these three (up to 8 types, 150 seconds each) end at .671, .674, .663.

*All pairs* (`srch.cpp`): value = ratio 1-(1-S)/(1-larger level) at any open pair with 1-level >= .12, tiny masses down to 1e-6 allowed.

| rule | beta | start | seconds | largest ratio | S there, finest step |
|---|---|---|---|---|---|
| M(.4) 7040 | 2.002 | random, two seeds, 5 restarts each | 200 each | .524, .646 | .949, .841 |
| M(.4) 7040 | 2.002 | climbs from sched_c4, e1, s7, d3 | 150 each | .631, .664, **.714**, .522 | .854, .966, .886, .968 |
| M(.4) 7040 | 2.002 | climbs from start_1, start_4 | 150 each | .542, .415 | .963, .968 |

*Known schedules, not adjusted* (`runs.txt`): the 13 files `../allplays/sched_*.txt` against M(.4) at beta 2.002, steps .01 to .0003: largest S .812, largest ratio .349; `sched_win.txt` gives .691, `sched_e1.txt` .626. The fixed plans of `replay.cpp` at beta 2.005, steps to .0006: largest S .9494, below the level .9501 that a single star reaches. On most of these plans **M(.4) gives a larger S than rule N** (for example .946 against .875 on the two-star plan), so M is not better everywhere. Layered attack: r = .077 (rule N .078). The hand-made plan `twostar_attack.cpp`, run later with B at level .5, .6 and .75, gives S below .002 at the target pair and at most .77 elsewhere.

This general search is **weak**: against rule N it reached only .67 to .92 from random starts and from detuned plans in runs of 34 to 105 seconds, never a win. So it has no positive control, and its silence about M says little. `pairs.cpp` has one, but sees only one kind of pair.

M(0) (no pair share) is worse: the general search found ratio .92 at beta 2.02 (.88 at the finest step), and a value above 1 that disappears at finer steps (S 1.04 at the three coarsest steps, .88 at the finest).

## What is not proved, and the next obstacle

* No bound S < 1 for M(pi), not even for twins or for one tiny star in an arbitrary environment.
* HEURISTIC, why M looks better: in a play of two sets of positive mass, third parties close pairs at both ends, so both ends have slack, and both are levelled. A set of positive mass then has largest F well below 1 when its level is 1/2. Only tiny stars on fresh vertices keep F = 1, and for two of them S <= 2 - sqrt2 = .59 by counting mass. The value .67 found by the search belongs to stars that are mixed with an environment.
* The next step would be a quantitative form of this: *in rule M, a type of level x that is still open with F >= q to fresh vertices has either positive open mass c(q), or partners that were on their curve during its plays.* With it one would have to bound S_uv for disjoint neighbourhoods. I have not found a proof from the static facts alone (U_v <= g, average level <= 1/beta, pair share, Cauchy-Schwarz for twins), and I have not shown that they are insufficient.
* The searches do not test: more than 6 macro types from random starts, tiny pairs whose neighbourhoods overlap in part, more than two orders of tiny types.

## Files and commands

`cd rulen; for p in plan5 pairs srch refine replay layer; do g++ -O3 -march=native -ffast-math -o /tmp/$p $p.cpp; done`

* `rulen.tex`: proofs. `python3 check.py > check.txt`: the inequalities (i)-(vi) in exact arithmetic on a grid, and the polynomial identity. This is a check of the hand proof, not a part of it.
* `plan5.cpp`, `plan5.txt`: the five-play plan; commands stand in the output. `independent.py`, `independent.txt`: `python3 independent.py 2.02 500 .7 .69 .68 .1 .01 .001 1e-7`, then 2000 steps.
* `pairs.cpp`: e.g. `SLICE=9 LOG=1 pairs 2.02 4050 5 1 90 60 - out.txt` (control), `SLICE=30 pairs 2.002 7040 6 11 180 60 - out.txt`. `pairs_N_11.txt`, `pairs_M_*.txt`: best schedules at beta 2.002; show one with `pairs 2.002 7040 6 1 0 100 pairs_M_12.txt /dev/null`.
* `srch.cpp`: general search; `refine.cpp`: one schedule at finer steps; `start_*.txt`: starts used. `replay.cpp`, `layer.cpp`: copies from `../allplays` with the new rules. `runs.txt`: outputs under the exact commands. The runs at beta 2.02 in the first table, the control runs of `srch` and the tests of M(0) were made one by one; their output is not stored, only the numbers here.
* All searches are limited by time and shared the machine with other jobs, so numbers will differ a little when repeated.
