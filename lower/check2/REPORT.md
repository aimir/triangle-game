# Adversarial check of `lower2.tex` ("q*(n) - sqrt(2n) is unbounded")

**Verdict: I found no error in any lemma or theorem.** Theorems 1 and 2 and the corollary follow as written (the corollary uses the cited theorem of
Lüderssen, Nießen and Rathke, which I did not look up). There is no SERIOUS finding. There are four SMALL ones; one of them is a false sentence, but it is in the
introduction and the proof does not use it.

This is a check by one AI agent, by hand and with the scripts in this folder. No person has checked it, and nothing is in Lean. The constants of
Theorem 1 are so large that no simulation can test the theorem itself. The simulations test the bookkeeping and the mechanism with practical constants.
I read the folder `ref/` only after my own check was finished.

| Statement | Verdict |
|---|---|
| Lemma "star" | correct, all constants recomputed |
| Lemma "hub" | correct |
| Theorem 2 | correct (at q = 10^6 the right side uses 88% of 100 q^(3/4); this gets better for larger q) |
| Lemma "round" | correct |
| Lemma "many" | correct; two conditions are not mentioned (finding 2) |
| Lemma "levels" | correct |
| Theorem 1 | correct |
| Corollary | correct if the cited theorem is |
| Remarks | correct |

## Findings

**1. SMALL (a false sentence in "The idea").** "If Maker gets a vertex with lead A after o(q) turns, then he plays the star there, and this wins for q up to
sqrt(2n) - 3/2 + A - o(1)." This is false for the lead z = d - c/q. In a plain star the forced answers do not contain the centre, so after i turns the centre has lead at
least i(i-1)/(2q), whatever Breaker does. After q^(2/3) turns that is about q^(1/3)/2, and nothing is won (`idea_paragraph.log`: q = 10^6, lead 50, Psi/q = -0.005). Taken
literally the sentence would make Theorem 1 trivial. The same holds for "otherwise x gets a large lead". The proof is not affected: it uses Psi at hubs, and z only at
leaves, which have at most D Maker edges.
*Repair:* "a vertex with lead A and only o(sqrt q) Maker edges", and for the hub: "otherwise Psi(x) gets large" (or: "x gets ahead by much more than the forced answers explain").

**2. SMALL (Lemma "many", "This is allowed").** Two hypotheses of the lemma for i are not mentioned there. (a) The number of turns: step s starts after at most
q/20 - eps q + s eps_1 q turns, and this is at most q/20 - eps_1 q because (s+1) eps_1 <= N eps_1 <= eps. (b) The lower bound for the sizes: |W_j^s| >= omega q/2 >= omega_s q. Also "the sizes do not
decrease" needs |U_s| <= ceil(|W_{i+1}|/8) <= ceil(|W_{i+1}|/2). All are true. *Repair:* one sentence.

**3. SMALL (wording in "The idea").** "So the leaves have lead almost 1" should be "all but a few leaves": Breaker can spend his O(q) extra claims on a constant number of leaves.

**4. SMALL (other files).** If this text is published, some sentences elsewhere are out of date: the last remark of `lower.tex` ("we do not know ... whether q*(n) - sqrt(2n) is bounded"), the
remark at the end of `exact/discrepancy.tex` ("A proof of q*(n) <= sqrt(2n)+O(1) would have to ..."), and the target "E = O(1)" in `o1/PLAN.md` and `o1/ROBUST_NOTES.md` (there it is called "not excluded"). By Theorem 1 an upper bound sqrt(2n)+O(1) does not exist.

Harmless and optional: in the star lemma L_1 >= n - p - c(x) is already true (the text subtracts x and its neighbours twice). In (clean) the statement z(v) >= 1 - 3 zeta for v in Y is not used later.

## What was checked, lemma by lemma

**Star.** Every claim of a turn is one of: at x; forced, y_j v with v in N_j; other (g_j). Threats at x are answered at x, so they cost nothing extra. Closed pairs between R_j and N_j: at v_0 before the star (B), at
other old neighbours before the star (A_1), at y_i before the star or before turn i (both ends were in R_i, so f_i), during the star (g, since forced pairs have both ends in N_j). Nothing is missing. Claims inside P, or between
P minus N_j and the outside, never matter. Each of the two conditions on y_j excludes less than a third of R_j, so together they are allowed. The induction for W_{j+1} uses only the claim for i <= j, and f_i, D_i only for i <= j: not
circular. u_j <= 0 is fine: the u_j are different integers, u(u+1) >= 0, and the sums run over all integers. End: L_j > 0 and strictly decreasing, so some threat is not answered. The constants 5, 10, 60, 1800, 1806, 18
and the halves of Gamma are right (`constants.log`).

**Hub.** A pair of two leaves was claimed when both were leaves, because each leaf was fresh. So c(x) <= iq - i(i-1)/2 - E_i and Psi(x) >= E_i - i/2. The smallest i with E_i >= Aq + i/2 gives (A+3/2)q.

**Theorem 2.** Checked: claims at h and y of all kinds, including x'h (not extra) and xy (extra); a closed pair hy can only come from the second phase; B <= kq + 4q; A_0 <= 5q; the last estimate; the passage to n.

**Round.** This is the heart, and it holds.
* *Kinds of claims at a clean vertex:* extra (at most zeta q), leaf pairs of the new hub, the pair with the new hub, and the pairs with the two vertices just played. This is complete. Leaves in Y were fresh, so for them this is all of c(v).
* *Type j < g:* c(y) is at most 3 zeta q + sum p_i, and at least the number of clean vertices of W_{j+1}. So sum p_i is large, and these claims are missing at the w_i.
* *Claims that lower two vertices.* After its moment of measuring, a vertex v in U loses by: pairs with the two vertices just played (at most 2 per turn, 2gM in all); extra claims with both ends in U (at most |U| at v); extra claims with one end in U.
  The last kind is counted once, and it is part of beta of the turn in which it is made, where it is missing at y or w. The other end can be in W_j, in Y, or outside; it does not matter. If that end is played later, the claim
  is inside its allowance of 3 zeta q and not counted twice. So the two-for-one effect of a claim is worth at most |U| 4gM/q, and this is small because Maker uses only M << zeta q vertices. *This is the reason why the lemma is true:* Breaker could
  balance Maker's gain only with claims whose two ends both matter, and there are too few such pairs.
* *Not playing all claims:* all estimates use "at most q", so this only helps Maker. *Giving up a hub:* covered by (A+1)q extra claims per round, a constant number of rounds.
* *Averaging:* E(v) <= D' for all v in U, so at least M omega/(8D') vertices have E >= 0. The g classes are right (Y goes with W_g).

**Many.** Order of the constants: omega, eps, D -> r, N, tau, eps_1 -> omega_0, D_0 -> omega_1, D_1 -> ... (at most N+1 steps) -> omega', D', q_0. No circle, nothing depends on q. The sets W_j^s exist: 1/8 + 1/4 < 1/2. The numbers stay in [a - eta_i, b).
N steps suffice (Nr >= 1 > 3/8). The gain c_i/2 - c_i/4 = c_i/4 is right.

**Levels, Theorem 1.** Turns eps/2 + eps/2; a runs through 1/2, 3/4, ..., A. Final vertex: sum over x in H of the claims at its leaf neighbours is at most D times all claims, so A_1 = O(q); B, A_0 <= eps q^2; Gamma <= 96 sqrt(eps) q + O(q^(2/3)); D^2/2 is a constant.
The floor and the passage from q to n are right, and "Maker wins for q" implies the same for smaller q.

## Attempts to refute the theorem

**A Breaker who keeps all leads bounded.** The natural one closes all pairs between touched vertices.
* If he does it at once, every new leaf y_i costs him about |W| claims away from the hub. After about A q/|W| turns the hub has Psi >= Aq. In `round.log` ("closeall pre=10") Maker has a winning hub after 5 to 13 turns, with |W| = q/4 per set. This breaks at Lemma "hub".
* If he waits until a leaf y is played and closes it then, the |W_{j+1}| claims are missing at w_1, ..., w_j. This breaks at (closed) and (typej).
* If he never closes y, it reaches lead g + 1 minus what he pays there: (typeg).
* If he lowers old vertices of U instead, the same claims are missing at the present pair (beta).
* For o(sqrt q) turns he succeeds, because then all touched pairs cost o(1) per turn. This is the remark in the text, and it is right. So a first phase of about sqrt q turns or more is necessary.

I found no Breaker between these cases, and the sum argument shows that there is none.

**Upper bounds.** sqrt(2n) + O(n^(1/2-c)) is compatible with a slowly growing gap. A set in which all pairs are closed can be worth sqrt(2 eps) q after eps q turns; this is the term 60 sqrt(A_0) in Gamma, and it is small against Aq because eps is chosen after A.

**Saved claims.** The proof must fail for the game with saving, and it does. A Breaker who saves during a hub phase makes Psi(x) large without a real advantage, so "winning hub" means nothing. The star lemma is then false, because "at most q - (d_j - w_j) - g_j claims at x
in this turn" fails. With k = zeta q turns he also saves about zeta q^2 claims, more than the |Y||W| = zeta omega q^2 pairs that Maker needs open.
The star lemma with Gamma = 0 on an empty board starts exactly at n = (q^2+3q)/2 + 3, which agrees with the exact threshold ceil(sqrt(2n-2) - 3/2) of that game.

## Scripts and logs

| File | What it does | Result |
|---|---|---|
| `constants.py` | all numerical inequalities, random parameters | all true |
| `star_check.py` | star lemma on a real board, q = 50; Maker takes the worst vertex his rule allows; four Breakers | Maker wins always at the bound of the lemma. Controls with Gamma scaled to 0.02 and 0 do lose, so the test can detect a failure |
| `star_slack.py` | slack that is really needed for A_0 prior claims (cliques, complete bipartite graphs) | about 4.3 sqrt(A_0) at most; the lemma allows 60 sqrt(A_0). So the exponent 1/2 is right for the new rule, also for the bipartite graphs that force A^(2/3) in the older lemma |
| `round_sim.py`, `run_round.py` | one round on a real board, q = 8000, a = 0.75 to 2.5, 11 Breakers (greedy with exponential weights, closing, splitting, attacks on old vertices, pre-closing, random mixtures). Every inequality of the accounting is asserted with the actual numbers | no assertion failed |
| `run_many.py` | the nested rounds with practical constants, from a = 1, 2, 3 | a + 1/4 reached against every Breaker tried. Against the closing Breaker this takes 1, 7 and 42 rounds: the second effect of the text is real |
| `idea_paragraph.py` | finding 1 | see above |

Limits: the runs use more generous constants than the proof, the greedy Breaker looks only one turn ahead, and `run_many.py` keeps the real smallest lead of a set instead of the guaranteed one.

## The point I trust least

The loss count in Lemma "round": that "extra" claims are the only ones that lower old vertices by more than a negligible amount, and that each is paid for at the present pair. I checked it by hand in every case, and the assertions agree. It is still the one step
that carries the whole theorem, and the one a human expert should read first. Second: the definition of "clean" is used at different moments of a cycle.
