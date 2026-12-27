# Can the local rule be carried over to the real game? (working notes)

Units: beta = q^2/n, level = Maker degree / q, S = threats of a pair / q. The assumption used is only: in the exact
type model, S <= 1 - eta(beta) for every beta > 2. Inequality (P) of `local/REDUCTION.md` is false and is not used anywhere here.

## Status

| Statement | Status |
|---|---|
| Rules that call vertices similar when their *current* degree is similar (partner uniform in the class, no cleaning) lose for every beta < 8/3 | proof in `obstacle.tex`, Theorem 1; checked only by me |
| The same rule with cleaning at a small rate | not proved; continuous model: S > 1 with centres of mass .002 at beta = 2.05 and .0005 at beta = 2.2 (`relabel.py`, rule `uniform`, with crowds) |
| The same with partners weighted by need inside the class | not proved; S = 1.02 at beta = 2.2 in the continuous model with tiny centres, 0.95 in the real game with n = 5000 |
| Similarity up to a tolerance, even with full history ("chain") | not proved; S = 0.92 in the real game, against 0.79 for the star |
| (D_beta), x_i(B)^2 <= (2/beta)\|B\| for all type sets B, gives S <= sqrt(2/beta) for any number of types | proved (`obstacle.tex`); (D_beta) itself is open |
| If Maker's graph is regular in the cut norm, the threats of all but delta n^2 pairs are as the types predict | proved (`obstacle.tex`), short |
| Candidate rule: partition by history + uniform partner + cleaning + closing of dense spots | no attack found, no proof; needs a stronger statement about the model ("excess model") |
| Transfer to sqrt 2 | not proved |

## The attack behind Theorem 1 ("relabel")

Two centres i0, i1, two small sets A0, A1, and the bulk F. While F and A1 have the same degree, i1 is raised on leaves in A1; the
free claims at i1 go to F and A1 alike, so most are wasted on F. Then F is raised to the degree of A0, and i0 is raised on A0.
A1 stays open to i0 and A0 open to i1, so the pair i0 i1 has twice the threats of one star. The star level at which a vertex is
exhausted is 1 - sqrt(1 - 2/beta), which is above 1/2 exactly for beta < 8/3.

## Continuous model with hidden blocks (`blind.cpp`)

K classes, each split in R blocks of equal mass that the rule cannot tell apart; free claims are spread over the class pair.
Best S found, a lower bound for Maker's true value (search with min(T_i,T_j) >= CT):

| beta | CT | exact rule, R = 1 | blind, R = 4 |
|---|---|---|---|
| 2.0 | .05 | 0.876 | 0.886 |
| 2.0 | .1 | 0.774 | 0.844 |
| 2.0 | .2 | 0.603 | 0.763 |
| 2.2 | .1 | 0.572 | 0.664 |
| 2.2 | .2 | 0.530 | 0.673 |

The star has 1.0 at beta = 2 and 0.698 at beta = 2.2. So hidden blocks help Maker but were never found to beat the star.
`pool.cpp` does not converge near exhaustion; do not use its output (`pout_*`, `runs3.log`).

## Real game (`real.cpp`, copy of `checks/sim2/sim2.cpp` with more rules and Makers)

n = 5000, q = 103, beta = 2.122, largest S/q over the game, three seeds (decoy: one). Nobody reached 1.
    2.122
      star     T 0.913/0.913/0.913  G 0.913/0.903/0.903  N 0.786/0.786/0.786  U 0.864/0.864/0.864  V 0.786/0.786/0.786  H 0.786/0.786/0.786
      relabel  T 0.544/0.544/0.553  G 0.650/0.650/0.660  N 0.951/0.942/0.942  U 0.942/0.942/0.961  V 0.932/0.932/0.942  H 0.650/0.641/0.631
      nested   T 0.864/0.854/0.864  G 0.806/0.806/0.806  N 0.670/0.670/0.660  U 0.893/0.893/0.922  V 0.660/0.660/0.660  H 0.670/0.670/0.660
      decoy    T 0.650  G 0.670  N 0.447  U 0.456  V 0.447  H 0.447

Rules: T theorem 2 with hedges, G partner by need among all vertices, N level class and need, U level class, half at each end, uniform;
V level class, needier end, uniform; H level class at all earlier snapshots too. The level rules N, U, V are good against the star
and bad against the relabel attack; H is good against all four.

Chain attack (`real_new.cpp`, `chain=1`): F gets a degree that is within the tolerance of both A0 and A1, while A0 and A1 differ
by more than the tolerance. Nothing has to be relabelled, so memory does not help. S = 0.92 against N and also against H (which compares with a
tolerance), 0.25 against rule C (same history, but the classes are cells, so similarity is an equivalence relation), 0.51 against T.

## What a rule must satisfy (conclusions so far, 2nd round)

1. Memory: two vertices that were once different must stay different (otherwise relabel).
2. Transitivity: "similar" must be an equivalence relation, i.e. a partition (otherwise chain). This also excludes "v' shares a Maker
   neighbour with v" and other random-walk rules: let F share neighbours with A0 and with A1, but A0 and A1 not with each other.
3. Cleaning: all attacks with tiny sets of centres are answered by closing pairs that are nearly full (S >= 1 - eta) at a rate eps q per turn.
   Theorem 1 uses two single centres, so it says nothing about level rules *with* cleaning. To be checked: centres of positive mass.
4. What is left is: partition by history + partner random in the part + cleaning. Its limit is the blind model above.

Need-weighted rule without any classes, i.e. free claims on pairs whose two ends are both most in need (`need_mm.cpp`, POOL 3; MM = least mass of the
two types of the final pair, because pairs of tiny types can be cleaned):

| beta | MM | best S found |
|---|---|---|
| 2.2 | none (types down to .0014) | 1.03 |
| 2.2 | .03 | 0.842 |
| 2.02 | .03 | 0.937 |

Both searches with MM end with final types exactly at the bound, so smaller mass helps Maker.
Idea under test: put the claims at the needier end z on the open partners w with the largest threat count S(z,w). This needs no types at all.

Searches with claims put first on the most threatened partners (POOL 5): worse, not better (S = 1.05 to 1.19 at beta = 2.02 with MM = .01,
0.94 at beta = 2.2). The hosts of the final stars are not in need, so a rule that looks only at need or danger leaves them open.

## Where a proof of transfer would break (3rd round, sketch)

- Good news: for a *fixed* set Y (e.g. Y = U_v) and Maker's graph regular in the cut norm, |N(u) n Y| is as predicted by the types for all but
  delta n vertices u. (Take X = the set of bad u and count edges between X and Y.) So T is right for all but delta n^2 pairs, and few pairs and few vertices
  can be cleaned. Parallel tiny blocks are dense spots; they can be detected by codegrees >= k0 and closed at cost eps.
- Bad news: Maker plays only n q pairs, so all his plays can be among the delta n^2 atypical pairs. Example: a graph with few 4-cycles.
  For a typical pair T_u(v) = x exp(-beta x^2) F in one homogeneous type; if Maker always picks v with no common neighbours with N(u),
  it is x F. Forced claims are then never "already done". `pess.cpp` is the model of this. To be tested in the real game with announced types.

## The model that a transfer would have to control (`excess.cpp`)

"Excess" model: exact typed rule, but at each play Maker may choose how many of the possible threats are real, up to the value computed with the
survival F under random claims only (forced claims never close the pairs that matter for the play). The final pair is typical, so its S uses the true
unclaimed fraction W (atypical pairs are few and can be cleaned). beta = 2.05, both threat terms >= .1, S of the star 0.844:

| types | best S found |
|---|---|
| 2 | 0.589 |
| 3 | 0.610 |
| 4 | 0.656 |

So the strengthened statement looks as safe as the original one. If instead the final pair is also atypical (`pess.cpp`), Maker gets 1.08 at
beta = 2.05 with 3 types; such pairs (a star inside a group of about q vertices without common neighbours, `groups.py`) are only O(q) per vertex, so cleaning removes them.
