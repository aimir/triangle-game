# The excess model: a Maker plan just above beta = 2, and its limits

Status: numerical solution of model equations plus a hand explanation. Not a statement about the real game.
**This note replaces an earlier version that claimed too much; see "Corrections".**

## Two versions of the model
`transfer/obstacle.tex` defines the excess model with one number theta in [0,1] per play. That version cannot even represent an ordinary (typical) play
when W/F differs between neighbour types. In the *per-type version* Maker has, for each neighbour type separately, either the typical number of
threats (computed with W) or the largest possible one (computed with F). It contains the exact model.

## Result, per-type version
There is an explicit schedule after which all pairs between two small sets I and J are open and carry more than q threats.

| code | beta | mass of I and J | step | threats of a pair (I,J), in units of q |
|---|---|---|---|---|
| `recheck.py` | 2.01 | 1e-8 | .0005 | 1.12 |
| `recheck.py` | 2.02 | 1e-7 | .001 and .0005 | 1.04 |

(`recheck_half.txt`. `recheck.py` is separate from `attack2.py`/`attack3.py` and uses no floors.)

## How large can I and J be?
Best value found by a short random search over the sizes in the plan (`massopt.py`, `massopt.txt`; search results, not bounds):

| beta | 1e-7 | 1e-6 | 1e-5 | 1e-4 | 1e-3 | 5e-3 |
|---|---|---|---|---|---|---|
| 2.01 | 1.24 | 1.22 | 1.19 | 1.02 | 0.85 | 0.64 |
| 2.002 | | | | 1.11 | 0.83 | |

At beta = 2.05 and mass 1e-6 the best found was 0.88.

So the plan needs tiny final sets. A Breaker who also spends eps q claims per turn on closing nearly full pairs ("cleaning") can close all of I x J when the
mass of I and J is below about eps beta x, and he can afford eps up to a fraction of beta - 2. **The plan is therefore no evidence against
"partition + uniform partner + cleaning".** It does show that cleaning is needed, not just convenient.

## The schedule
Hosts R^I and R^J, each with one large level class and many tiny ones; bulk B.
1. Raise all of R^I on B, then all of R^J on B. Hosts of one set close each other through common neighbours in B, which costs Maker little.
2. Each i in I plays hosts r_t in R^I in the order of decreasing level, with level(r_t) = min(p, 1-t) when i has level t. Maker picks hosts
   whose B-neighbourhoods are disjoint and which are still open to each other. Then i r_t has t + level(r_t) threats, close to q, so almost
   nothing is left for free claims at i, and i passes the level sqrt|R^I| that a star on R^I could reach. The same for J on R^J.
   This uses up the last open host-host pairs, which is why I and J have to be so small.
3. R^I stays open to J and R^J open to I, so a pair ij has x_i + x_j > 1.

## What would now be needed for sqrt 2 along this route
S <= 1 - eta(beta) in the per-type version for all final pairs whose two types have mass at least c (beta - 2), together with the transfer steps (i)-(iii)
of `transfer/obstacle.tex`. Not proved and only lightly tested.

## Corrections
- The first version said that the statement asked for in `transfer/obstacle.tex` is false. As worded there (one theta per play) this is **not** established:
  with one theta the schedule stalls, the second host set stopping at level about 0.64 instead of 0.78 (`diag.py`, run against the first version of `recheck.py`).
  `attack2.py` keeps a floor under W, which amounts to a choice per neighbour type.
- It listed beta = 2.03. `recheck.py` did not confirm this value (best 0.94).
- It drew conclusions about the real game without considering cleaning.
