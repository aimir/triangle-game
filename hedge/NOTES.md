# A repaired Breaker rule in the more realistic model (numerical, model only)

Nothing here is proved, and nothing here is a statement about the real game. The model is that of `excess/`: vertices come in types, and Maker may
pick pairs that are not typical for their type. There an explicit Maker plan beats the simple rule "answer inside the two played types" for q^2/n close to 2.
This folder tests a rule built to stop that plan. b stands for q^2/n; sqrt 2 corresponds to b = 2.

## The rule
Write X_u for the expected number of Maker neighbours of u that a random vertex would still see, and T_u(w) for the number that w really sees, both in units of q.
An open pair uw with T_u(w) far below X_u is harmless for u, so it is counted with the smaller weight 1 - (X_u - T_u(w)). Breaker

1. first claims what each end of the played pair *needs*, so that the weighted number of its open pairs stays below 1 - (b/2)(2X - X^2);
2. spends the rest on random pairs at the two ends, which lowers the threats of all pairs there.

A share a0(1-X) of the open pairs, those with the lowest weights, is counted fully instead. This **reserve** is what the experiments are about. Without it
Maker can use up the low-weight pairs of a vertex with threats that Breaker has to answer anyway, and the vertex then survives longer than a plain star.

## Three measurements
* **leftover**: how far a star continued at some vertex would get beyond q edges. Positive means the rule fails. A plain star gives 2/b - 1 (slightly negative).
* **two-sided**: the largest number of threats S at a pair where both ends contribute at least .05 q. S > 1 means Maker wins.
* **host plan**: S reached by the plan of `excess/` that beats the simple rule.

## Results
Final simulator (`final.sh`, output `final.txt` and `final_200005.txt`; table by `mkres.py`). Each search ran 45 to 100 seconds; two of the five started at random, three from plans that beat earlier versions.

| q^2/n | reserve | leftover, best of 5 searches (plain star) | two-sided S | host plan S | simple rule, host plan S |
|---|---|---|---|---|---|
| 2.0005 | .5(1-X) | -0.0002 (-0.0003) | 0.81 | 0.86 | 1.30 to 1.40 |
| 2.0005 | .4(1-X) | -0.0002 (-0.0003) | 0.74 | 0.86 | 1.30 to 1.40 |
| 2.0005 | .3(1-X) | -0.0002 (-0.0003) | 0.74 | 0.80 | 1.30 to 1.40 |
| 2.0005 | tabulated, .35 | -0.0001 (-0.0003) | 0.77 | 0.92 | 1.30 to 1.40 |
| 2.00005 | .4(1-X) | -0.0000 (-0.0000) | 0.74 | 0.83 | not run |
| 2.00005 | .5(1-X) | +0.0000 (-0.0000) | 0.74 | 0.78 | not run |

The repaired rule was not beaten in any of these runs. The simple rule loses to the host plan in the same simulator (S = 1.30 and 1.40 at 2.0005, 1.21 and 1.36 at 2.01), so the simulator does see that failure.
At 2.00005 the value for a plain star (-0.00003) is smaller than the error of the time steps. There the sign of the leftover means nothing; the runs only show that nothing gets clearly beyond a star.

**Fine steps.** In `realgame/` a failure of another rule could only be seen with fine time steps, and the searches above use a coarse step (.02) inside. So I also searched with step .002 (`finestep*.sh`, 300 seconds each, 4 or 5 types,
random starts, the two-star plan of `realgame/` and plan 1): largest leftover -.0002, again nothing beyond a star.

## Corrections made on the way
* An early version failed for reserve 0.3 (leftover +.018, plan 1 in `plans.txt`). That version let Maker play untypical partners after all of them had been closed: the average of T_i(j) over
  the open j had already dropped to 0. A mean of non-negative numbers that is 0 leaves nothing to pick, so `sim_c.h` now forbids it. **This condition decides the outcome:**
  without it (`CAP=-1`) plan 1 wins against reserves .3 and .4, and plans 2 and 3 win against a tabulated reserve shape.
* For a while Maker's partners were also limited to 20 times the average. That number was arbitrary, so it is off in the final runs (`CAP=1e9`). The unfinished runs with that limit are in `final_cap20.txt`.
* The drop of the average was once not reduced when later threats closed the same pairs, which counted some closings twice in Breaker's favour. Fixed (`BS=1`); it changed little.
* Scans of 7 to 13 seconds per setting (`trade.sh`, `trade_t.sh`) do not even find plan 1 where it is known to win. They are not evidence of safety.

## What this means
* It removes one reason to doubt sqrt 2: the plan of `excess/` is a failure of the simple rule, not of every rule.
* It is weak evidence. A random search over at most 9 types can miss a plan, and earlier searches in this project did miss one.
* **What is missing for a proof.** Random claims seem to be needed (by a hand calculation, not a proof, Maker reaches 2(2 - sqrt 2) = 1.17 q threats without them), they are paid for by pairs that threats have already closed, and the
  reserve must cover the difference. I have no inequality that shows this always adds up near b = 2.

## The step of the model proof that breaks
`prove_P/D_proof.tex` proves the simple rule safe when all pairs are typical. Its inequality (sat), z >= y - 1 + e^(-y), says that threats answered at a vertex overlap
at least as much as random ones, which frees claims for Breaker. In the real game Maker can choose neighbourhoods that do not overlap at all: in the point-line graph of a finite projective plane
two points have exactly one common neighbour, and the degrees are of order sqrt n as needed. Then the overlap coming from threats is 0, (sat) fails, and the contradiction at the end of the proof is lost.
A proof for the real game has to replace this step. The untypical counts in `excess/` model exactly this freedom.

## Files
`sim_c.h` final simulator; `search_c.cpp` random search; `search_d.cpp` the same, started from `plans.txt` (`PLAN=1..6`; 1 to 3 beat earlier versions, 4 to 6 are two-star plans; `REPLAY=1` only evaluates); `plan_c.cpp` the host plan; `final.sh` with output `final*.txt`.
`sim.h`, `sim_t.h` and the programs using them are earlier versions, kept because the older `.txt` files come from them. `selfcons.py` is a heuristic for the shape of the reserve (`atab.h`).
Arguments of the search programs: b, rule (0 simple, 1 repaired), a0, types, plays, smallest mass, seed, seconds, exponent of the reserve (-1: tabulated), 0, CT, objective.
