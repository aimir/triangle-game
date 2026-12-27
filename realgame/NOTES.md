# What the failure in the excess model means for the real game

Question: is q* = (sqrt2 + o(1)) sqrt n?  **Not settled here, in either direction.**
Units: beta = q^2/n, level x = Maker degree / q, S_ij = T_i(j) + T_j(i) = threats of the open pair ij in units of q. sqrt2 corresponds to beta = 2.
Every statement is marked PROVED, NUMERICAL (computed, not proved) or HEURISTIC (hand calculation, not checked as a proof).

## 1. Proved
**1a. Threat counts for class-wise random claims, for any Maker graph** (`typed_concentration.tex`, full proof there; re-derived line by line by the lead agent, no gap found; no person has checked it).
Suppose each of Breaker's free claims goes from a vertex x to a uniformly random open partner inside a class C, where x and C depend only on the past, with boundedly
many classes that are only ever refined. Let pi_wv be the product of (1 - 1/|U_x cap C|) over the free claims that could have hit wv. Then whp, for every u, all but O(log n)
vertices v satisfy at all times  |N(u) cap U_v| <= sum_{w in N(u)} pi_wv + O(eps) q.
No regularity of Maker's graph is assumed: whatever untypical pairs Maker picks, he gets no more threats than the survival probability F of the *free* claims allows.
So the model P below bounds the real threats from above, up to few exceptional pairs. Not done: the cleaning of the exceptional pairs, and the step from individual
vertices to finitely many types.

**1b. Counting bound for one pair.** Fix a pair {i,j}. Let Breaker answer every threat and put all other claims of a turn at i when Maker plays at i (likewise j; other turns are arbitrary).
A play i-r forces T_i(r) q claims at r and T_r(i) q at i, so i receives (1 - T_i(r)) q claims in total. As i can receive at most n claims,
    x_i - (1/q) * sum over hosts r_t of T_i(r_t)  <=  1/beta      (T_i(r_t) taken when r_t is played),   and the same for j.
Since S_ij <= x_i + x_j, a pair with S_ij > 1 needs  (1/q)[sum_t T_i(r_t) + sum_t T_j(s_t)] > 1 - 2/beta.
In words: **the quantity Maker needs is hosts that are still open to one another.** If the hosts of i, and those of j, are closed among themselves, then x_i, x_j <= 1/beta < 1/2 and the pair is harmless.
This holds as long as Breaker has not lost elsewhere. Limits: Breaker is assumed to know the pair in advance, and the required amount 1 - 2/beta tends to 0 as beta -> 2. So this shows which quantity matters, but does not give a strategy.

## 2. The model P and a Breaker rule (NUMERICAL)
Model P (`pfluid.h`): vertex types with masses m, threats computed with F (survival of free claims only), free claims may go anywhere, and types with the same history cannot be told apart.
Maker wins in P iff some pair type with open mass gets S > 1. Maker always takes the largest number of threats; the option of taking fewer is not modelled.

**Star danger.** For a type i and a set K of types open to i:   SD_i(K) = (mass of K open to i) / C_i(K),
    C_i(K) = beta [ (1-S)^2/2 + T^K (1-S) ] / F_KK ,   S = mean of S_ik over K, T^K = the part of the forced claims at i that lands in K, F_KK = mean F inside K.
C_i(K) is (HEURISTIC) the number of claims Breaker still gets inside K if Maker now plays a star from i into K. At the start SD = 2/beta.
**Rule 1** puts the free claims, in small portions, on the pair of classes that lowers a soft maximum of all SD_i(K) (and of the total count U_i against (1 - max T_i)^2) fastest.
Variant 1c first claims all pairs with S > .95 ("cleaning"); variant 1n has no such priority. **1c was my original rule. I switched to 1n after 1c had been beaten**, so 1n has been tested less.

**Sufficient statement (Q).** *For every beta > 2 there are eta > 0 and a rule in P with boundedly many classes such that, for every Maker schedule, S_ij <= 1 - eta for all open pairs up to few exceptional ones.*
With 1a, (Q) plus the two missing steps named there should give sqrt 2 (HEURISTIC: that deduction is a plan, not a written proof).

### Results
* **Rule 1c fails in P.** At beta = 2.005 two simultaneous stars from small sets of different mass (.0147 and .0050, a single play, last block of `finalb.txt`) reach S = 1.19 and then 3.59.
  Re-run after the agent finished (`replay2.cpp`, no. 6; lam 800, 12 portions; largest S at each step size):

  | beta | .01 | .005 | .0025 | .00125 | .000625 |
  |---|---|---|---|---|---|
  | 2.005 | .995 | 3.593 | 3.594 | 3.593 | 3.593 |
  | 2.02 | .984 | .989 | 3.593 | 3.593 | 3.593 |
  | 2.05 | .984 | .984 | 3.592 | 3.592 | 3.592 |
  | 2.1 | .974 | .974 | 3.589 | 3.589 | 3.589 |
  | 2.2 | .952 | .957 | .982 | .986 | .984 |

  So the failure is real (it settles as the step shrinks, also for lam 300 and 3000 and 40 portions), but **coarse steps hide it**. The agent's first version of this note said that it holds from step .01 on; that was wrong.
  The open mass left with S > 1 is small, about .0011-.0017.
  Rule 1n answers the same schedule in all these cases (S <= .967).
  Reason (traced, `trace.cpp`): cleaning the larger star takes the claims that the smaller one needs, though the larger star would have closed by itself. A first schedule of this kind (no. 1) gives S = 1.108 for steps from .01 down to .0006 at beta = 2.005,
  still 1.104 at 2.05 and .970 at 2.1. That one is sensitive to the constants: with kap = .0003 instead of .003, or lam = 2000 instead of 800, S stays below 1 there.
  This is the same tension as in `excess/`: near beta = 2 there is no budget for cleaning.
* **Rule 1n: no schedule with S > 1 found.** Searches whose objective is S itself (`search.cpp`, `final.sh`), accepting only what holds at steps h, h/2 and h/4 (h = .01). **These searches cannot find a failure that coarse steps hide**, like the one above; the fine-step searches below were added for that reason:

| beta | types / plays | start | schedules tried | largest S (h / h/2 / h/4) |
|---|---|---|---|---|
| 2.005 | 4 / 7 | schedule 1 | 33,937 | .970 / .974 / .972 |
| 2.005 | 3 / 6 | random | 78,521 | .967 / .967 / .967 |
| 2.02 | 4 / 7 | schedule 3 | 32,921 | .967 / .967 / .967 |
| 2.02 | 4 / 7 | random | 29,389 | .993 / .994 / .994 |
| 2.02 | 5 / 8 | schedule 4 | 12,724 | .967 / .967 / .967 |

  **Fine-step searches** (added by the lead agent; `finestep.sh`, h = .0025 from the start, beta = 2.005, same objective):

| rule | start | schedules tried | largest S (h / h/2 / h/4) |
|---|---|---|---|
| 1c | two-star plan (control) | 14,668 | 3.594 / 3.594 / 3.594 |
| 1c | random (control) | 18,512 | 6.995 / 6.995 / 6.995 |
| 1n | two-star plan | 6,539 | .980 / .980 / .980 |
| 1n | random | 9,251 | .967 / .967 / .967 |

  The second line shows that a search of this size does find the weakness of 1c without help. It finds none in 1n. That is better evidence than the coarse searches above, still far from a proof.

  (Number of evaluations, a few per candidate.) The value .994 is no approaching win as far as I can see: it hardly depends on beta (.993 at 2.0005, .988 at 2.1), SD is only .82, and it is reached on open mass about .001, where a losing star also ends near 1.

  For comparison: a star that just loses at beta = 2 has open mass (1-S)^2, so S = .968 at the cut-off .001 (hand calculation).
* **"SD never exceeds 1" is false for rule 1n** (`replay2.cpp`, no. 3): SD reaches 1.5-1.7 at beta = 2.02 and 2.1 and 1.05 at 2.2, at steps .0025 and .00125. But S stays below .60 there, so Maker does not win, and with 40 instead of 12 portions per step SD stays at .94.
  So SD is a guide for the rule, **not** an invariant, and (Q) must be stated with S, not with SD.
* The plan of `excess/attack3.py`, hosts raised on the bulk only, largest SD on sets with mean S in [.15,.8], steps .01 / .005:

| beta | rule 0 (type-uniform) | rule 1 (1c and 1n agree) |
|---|---|---|
| 2.0001 | 2.49 / 2.65 | .944 / .945 |
| 2.01 | 2.31 / 2.47 | .938 / .938 |
| 2.05 | 1.71 / 1.85 | .916 / .914 |

  Against rule 1 the final pairs (I,J) of that plan are closed before I and J can be raised. My rule 0 run shows SD > 1, but its final pair only reaches S = .28-.47 because I and J get stuck. By the point above, SD > 1 alone is no win,
  so this does **not** reproduce the value 1.12 of `excess/recheck.py`.
* Other structured attacks against 1n (`CLEAN=9 ./attacks`): star, relabel, nested host sets (KL, KLKL), macro-relabel, steer: largest SD between .75 and .985 at beta 2.02-2.05.

## 3. Real-game simulation (NUMERICAL)
`realsim.cpp`, n = 4000, q = ceil(sqrt(beta n)); Maker picks partners by actual threat counts. Largest S/q seen (two seeds; > 1 = Maker wins). `realruns.txt`.
L = partner uniform in its type, U = uniform over all partners at both ends, G = rule 1c on measured statistics.

| attack | beta = 2.116: L | U | G | beta = 2.209: L | U | G |
|---|---|---|---|---|---|---|
| star | .72 | **1.01 wins** | .85 | .66 | **1.01 wins** | .83 |
| H (inner play, then star), h=.1 | .58 | .74 | .67 | .55 | .70 | .65 |
| H, h=.3 | .40 | .46 | .45 | .39 | .43 | .44 |
| KL (levels .33 / .5) | .59 / .58 | .35 / .37 | .40 / .37 | .57 / .54 | .35 / .36 | .34 / .36 |
| steer | .73 | .91 | .85 | .67 | .89 | .86 |
| attack3 | .63 | .73 | .55 | .62 | .71 | .53 |

* Sanity check: at beta = 1.72 and 1.94 the star wins against all three rules, as it must.
* **G lost to a plain star with my first settings** (beta 2.07 and 2.12; refresh every 26 turns, lam 150, cleaning .03): 8-25 % of its claims went to useless pairs, more than the margin near beta = 2 allows. The settings in the table
  (refresh every 5 turns, lam 600, cleaning .01) were chosen after seeing this on seed 1, then frozen and run on seeds 11, 12.
* **Rule 1n and the two-star attack** (`realruns2.sh/.txt`, seeds 11 and 12): 1n gives star .85, H .66, steer .85-.86, attack3 .54-.55 at beta 2.116. The two-star sizes that beat 1c in P give no win in the real game at beta 2.07 or 2.116 against 1c (.86-.88), 1n (.87-.88) or L (.72-.75).
  So the failure of 1c in P did not show up at n = 4000. The small sets are 59 and 20 vertices, the P result is for beta = 2.005, and Maker here always raises the vertex of lowest degree, which is not exactly the P schedule.
* These runs do **not** show that G is better than L: L survived everything too. The plan that beats L in the model needs final sets of mass about 1e-4 or less, i.e. less than one vertex at n = 4000, and beta much closer to 2 (at beta = 2.05 it already fails in the model, `excess/NOTES.md`). So these runs cannot test it.
  In the simulated attack3 against L the final pairs reached S about .3 only. Two seeds and seven attack settings are a small sample.

## 4. What failed, and why
* **Direction A (a Maker win above 2).** No strategy found. HEURISTIC reasons: (i) host-host pairs, needed by 1b, can be closed cheaply by a Breaker who looks for them; (ii) hosts can force i's free claims away from a set only up to level about 1/3, below the 1/2 needed;
  (iii) hosts of level y need mass (beta/2)(2y-y^2) to absorb their claims and (beta/2)(1-y)^2 to keep i alive, together beta/2 > 1.
* **"The soft maximum Phi of the star dangers never increases" is false as a statement about arbitrary states** (`static.cpp`, NUMERICAL). At beta = 2.05 there are two-type states with Phi at its allowed value where Phi grows although the rule answers as it should. (Only the rule's own greedy answer was tested, not every possible one.)
  One of them leads to SD = 1.064 (`cont.cpp`, same at half step), but it cannot occur in a game because it contains no free claims. If free claims are counted as well, growth remains where a small set is almost closed inside; there it dies out (SD .983, `cont2.cpp`).
  The three-type searches were weak: they did not even find the two-type examples.
* **False alarms and errors of mine.** (i) SD = 3.0 at beta = 2.005 with lam = 3000 is an artefact: with lam = 800 the same schedule gives .9977 = 2/beta for all steps <= .01 (`replay.cpp`). The rule reacts too coarsely when lam * step is large, and then halving the step once is *not* a sufficient check.
  (ii) A value 1.61 in `seeds.txt` was a starting schedule never checked at half step (.60 there). (iii) The soft maximum overflowed for SD > 1.9 at lam = 800, after which the rule made no claims. Fixed. It affects `noclean1.txt` and `noclean2.txt`, whose values 3.0 must not be used.
  (iv) The beta = 2.005 rows of `seeds.txt` and `rerun.txt` have lam * step = 60, and all searches before `final.sh` used SD, not S, as objective. They are weak evidence.
* Rules that fail in P (HEURISTIC): uniform claims at the two played vertices, for beta below about 2.27; "close all pairs with x_a + x_b >= 1", judged by levels only.

## 5. Relation to the notes in `excess/`
The type-uniform rule fails in the excess model near beta = 2 when Maker may choose per neighbour type; with one theta per play this is not established (see the corrections in `excess/NOTES.md`). Rule 1 answers that plan by claiming away from the played pair.
So that failure belongs to the *rule*. Rule 1n survived what I tried, but rule 1c also survived my first searches and then lost to a simple attack, so survival in searches of this size is weak evidence. It does not tell whether sqrt 2 is the right constant.

## 6. Next step
Settle (Q) in the smallest case that already beat a rule: several simultaneous stars from small sets of different mass into the bulk, and one small set H played inside. The state is a handful of numbers there. Find the right rule for sharing claims between stars at different stages, and a potential that counts S and the open pairs inside H.
A proof there would show what the general potential must look like; a Maker win there at some beta > 2 for *every* sharing rule would be the first real evidence against sqrt 2 (P is generous to Maker, so it would still have to be carried over to the real game).

## Files
`pfluid.h` model and rules; `attacks.cpp`, `search.cpp`, `replay.cpp`, `cont.cpp`, `cont2.cpp`, `static.cpp` tests in P; `realsim.cpp`, `realruns.sh/.txt` real game; `final.sh`, `finala.txt`, `finalb.txt` last searches of the agent (objective S); `finestep.sh`, `finestep_*.txt` fine-step searches; `seeds.*`, `rerun.txt`, `viol.txt`, `fine*.txt`, `noclean*.txt` earlier search output (objective SD, see section 4); `trace.cpp`, `trace3.cpp`, `replay2.cpp` traces. Compile with `g++ -O3 -march=native`.
