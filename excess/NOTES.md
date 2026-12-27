# The excess model: Maker beats the type-uniform rule slightly above beta = 2

Status: numerical solution of the model equations plus a hand explanation. Checked by one party only. Not a statement about the real game.

`transfer/obstacle.tex`, Section "Which rule is left", asks for S <= 1 - eta(beta) in the *excess model* for every beta > 2. **That statement is false.**
`attack3.py` (run through `t3.py beta x mI0 mJ0 h`) follows an explicit schedule and ends with a positive proportion of open pairs that have more than q threats:

| beta | x | mI0 | mJ0 | step | threats of a typical open pair (I,J) | open share of I x J |
|---|---|---|---|---|---|---|
| 2.01 | .56 | .12 | .03 | .002 and .001 | 1.12 | 1.0 |
| 2.02 | .56 | .25 | .06 | .002 and .001 | 1.12 | 1.0 |
| 2.02 | .53 | .20 | .05 | .001 | 1.06 | 1.0 |
| 2.03 | .54 | .30 | .075 | .002 | 1.08 | 1.0 |

At beta = 2.04 and 2.05 the sizes tried here fail. I did not search for the largest beta.

## The schedule
Small sets I, J; hosts R^I and R^J, each with one large level class and many tiny ones; bulk B.
1. Raise all of R^I on B, then all of R^J on B. Hosts of one set close each other through common neighbours in B, which costs Maker little.
2. Each i in I plays hosts r_t in R^I in the order of decreasing level, with level(r_t) = min(p, 1-t) when i has level t. Maker picks hosts
   whose B-neighbourhoods are disjoint and which are still open to each other. Then i r_t has t + level(r_t) threats, close to q, so almost
   nothing is left for free claims at i, and i passes the level sqrt|R^I| that a star on R^I could reach. The same for J on R^J.
3. R^I stays open to J and R^J open to I, so a pair ij has x_i + x_j > 1.

## Why this does not contradict `prove_P/D_proof.tex`
That proof uses that forced claims at i thin its open set at random (inequality "sat") and that the partners of i are as closed to each other
as their types say ("row"). Maker violates both by choosing the played pairs among atypical ones. In the type-exact model S <= sqrt(2/beta) stands.

## What it means
- A proof of sqrt 2 cannot go through "partition + uniform partner in the class" and this model alone.
- Not shown: that Maker can do this in the real game. He would need the hosts' neighbourhoods as a design with many near-perfect disjoint families,
  built against Breaker's claims.
- Not affected: the proved bound 1.452, whose Breaker chooses free claims by need and not by type.
