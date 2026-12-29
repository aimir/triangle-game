# Check of fast.tex and corner.tex

Written by an AI agent that did not write the two texts. No person has checked this report.
Object: the frozen copies `fast.tex` and `corner.tex` in this folder (sha256 in Section 8). Short names: [F] = fast.tex, [K] = corner.tex, [M] = o1/middle/middle.tex, [Q] = rate38/upper38.tex.

## 1. Result

**I found no false statement and no gap that is not routine.** All lemmas of [F] and [K] were re-derived line by line. The findings are MINOR (3) and WORDING (6).
The exponent 1/4 for the corner survives. The strongest condition that I find is kappa^2 q >= C L^25 (from Gamma <= ell in the loads), so K_0 = 26 is enough for [K].

What this does *not* say: the bound q*(n) <= sqrt(2n) + n^(1/4) polylog also needs [M, Theorem mid]. I read of [M] only the statement, the steps, the load lemma and every place where ell or Theta occurs.

| Statement | Verdict | How checked |
|---|---|---|
| [F] Theorem cal | correct | re-derived; one-step inequality tested on 268 524 random and adversarial configurations; potential followed in 27 small real games |
| [F] Corollary use (a), (b), (c) | correct | re-derived, all constants |
| [F] admissible claims | correct | re-derived |
| [F] Lemma cup, (since) | correct | re-derived; three water strategies for n = 10, 100, 1000 stay below the bound |
| [F] Theorem fast | correct (needs 4 e_1 <= 10^-4, see W1) | re-derived; [K] does not use it |
| [K] Lemma count (a)-(e) | correct | re-derived; the exact identities behind (b) tested in real games |
| [K] Lemma closed, lev, sets | correct | re-derived |
| [K] blocks, services, Lemma since, (D) | correct | re-derived |
| [K] Lemma load | correct | re-derived; (b) and disjointness for (c) tested in real games |
| [K] Proposition pair | correct, with the improved error 1/kappa | re-derived; algebra of the growth part tested |
| [K] Lemma short (all lists) | correct | re-derived |
| [K] Lemma dyad | correct | re-derived; all 0 <= s < t < 150, at most 3 windows per length occur (4 claimed) |
| [K] Proposition five (P1)-(P4) | correct | re-derived |
| [K] Lemma wk | correct | re-derived |
| [K] Lemma pay, C_5 = 29 | correct | re-derived; numbers recomputed (27.39 needed) |
| [K] Lemma hits, C_6 = 3042 | correct | re-derived |
| [K] proof of Theorem main | correct | re-derived; grid for the case distinction |
| [K] Proposition together | correct as a conditional statement | re-derived; the exchange (M3) -> (K1) checked at every use of ell, Theta in [M] |

## 2. Findings

### SERIOUS
None.

### MINOR
- **M1 ([K], Section 1.2 (N3) and [M]).** With ell = kappa q/L^12 the display (serv) of [M] changes: V <= 1 + (n/ell)(3 Theta/q) becomes C L^15 kappa^-2 (it was C L^9 kappa^-2), the error in (cal) becomes C L^16 kappa^-2 q, and it is <= n/L only for kappa^2 q >= C L^17. So the sentence "K_0 >= 12" there has to become K_0 >= 18. At all other places of [M] where ell occurs (hits (F2), (F3), Lemma with (serv) and the one after it) a smaller ell only helps, and Theta is the same. The claim of (N3) is therefore right, but the change has to be entered in [M].
- **M2 (definition of t\*).** [K] demands that some pair is open after every turn t < t\*, [M] does not. [F, Theorem cal] needs it (otherwise m_{t+1} is not defined; [Q] had a remark for this case, [F] dropped it). For the common proof the definition of [K] must be used. This is harmless for [M], since it is the stronger hypothesis.
- **M3 (proof of Proposition together).** "If he can make all free claims, and a pair is open after them, then t\*+1 has the same properties": the other claims of the turn may close the last open pairs. Then the game is over as well. Write "open after the turn"; the conclusion is the same.

### WORDING
- **W1.** [F] Section 1 allows e_1 <= 1/100, but "Admissible claims" and Theorem fast use eps = 10^-4 >= 4 e_1. Put e_1 <= 10^-4/4 into Section 1 or into Theorem fast.
- **W2.** Both texts cite `part2.tex`. The corrected version is `rate38/upper38.tex`; the labels used here (cal, use, load, pair) are the same there.
- **W3.** [F, (since)]: Lemma cup bounds the contents just before an emptying. At a time inside a round (for example t\*) let the round end without more water; then the bound holds there, too. One sentence is missing.
- **W4.** [K, (c2)]: "claims at levels <= lambda" uses Lemma lev(a) with s' = lambda + 1/q. The extra term (1+eps)/q is absorbed in CL^2/q.
- **W5.** [K] "There is an absolute constant w_0": the text's (eta) gives eta about 2*10^-20 and w_0 about 5*10^-40. As w >= sqrt(kappa)/2, the corner is non-empty only for kappa <= 4 w_0^2, about 10^-78. This is legitimate, but [M] must work for this w_0, so the reader should be told the size.
- **W6.** [K] Section Remarks calls 1/4 "the natural limit of this method". This is a heuristic remark, no lower bound is proved.

## 3. fast.tex, what was re-derived
**Theorem cal.** With f_t < phi: sum(s_F la_F Delta_F) <= f_t (v - m_t) <= phi (v - m_t), because v >= m_t and G_t(e_t) >= m_t (the pair e_t was open before the turn). a_F <= 2 f_t <= 2 phi, so |u| <= 1.575 s a + 2 c rho <= 7.2 c <= .18; e^u <= 1+u+u^2; u^2 <= 10.24 c s a + 16 c^2 rho. Coefficients at the end: 1.92 + 10.3 - 23 < 0 and 18.4 c - 1 < 0 for c <= 1/40. Phi <= (41/40)/(39/40). In a turn of another type v = m_t, a = 0 and only V moves; the inequality is still true. So the movement V must be counted over all turns, as the text does.
The rule uses f_t, the threats and the history before the turn only. Closings by other claims after the free claims only shrink the set of open pairs, which does not lower m_{t+1}.

**Corollary use.** Sum of phi_i over the types is geometric, <= Cq with C about 1/e_1; this is where the factor L of [Q] disappears in (a), (b). In (c) gamma_i phi_i = (1+e_1) n/q, so every type costs C(Lambda+V) *plays*, whatever its g is. (1+e_1)(1+eps/4) <= 1+eps for 4e_1 <= eps. The gain is real: the largest g does not occur.

**Theorem fast.** Step 1: V-up <= 1 + |A_T| + 2|X| (start, entries into A, entries into the level window, one increase of the admissibility factor per x). The three terms C nu q/(theta s), C L^2 and C L nu n/theta are right; the first two need the 2nd and 5th condition of (F). Step 2: rR >= U, so the list is closed in the round; (back) needs the 3rd and 4th condition. Step 3: k in A_T forces a completed service of k with start sigma and k in A'_sigma; if x was exposed at sigma, the pair xk would have been closed. So sigma < e and k is in the fixed set A'_e, known at time e. Correct. A vertex x that Maker plays only with boosted partners, or that becomes exposed just before many k enter A, is covered by this.

## 4. corner.tex, what was re-derived

**Order of the constants.** c_5 = 10^-7, C_3 = 50, C_5 = 29, C_6 = 142 + 100 C_5 = 3042, eta, w_0 = eta^2 contain no e_1: I recomputed each of them (C_3: 47.0 needed; C_5: 27.39 needed; C_6 uses sqrt(8)*50 = 141.5 and at most 46 ln(e/y) blocks). All constants that depend on e_1 or K_1 stand with a spare power of L. [M] takes e_1 small in terms of w_0, then K_1, K_0, n_0. No circle.

**Induction over time.** Each statement "for t <= t\*" uses (hyp) only for turns < t: through f_T >= q h, g_T <= C_0 and "the turn has a type". Levels at time t\* are <= 1 because they were < 1 before and grow by 1/q; then Lemma count(d) gives <= 1 - sqrt(kappa)/2. Lemma load is an induction of its own; in turn t it uses Lemma sets at time t+1 <= t\*, which rests on the free claims of turn t (already made) and not on loads. No circle.

**Proposition pair.** Re-derived completely.
- Threat side: the test is c^u/(2 Pi A q). It decreases only when some t_x is passed (<= n turns) or in a service of a load (<= 3 Theta/q per turn, <= nq/2 turns). Closings do not lower it, because closed partners stay in O^u until a service. Error C Pi q L(Lambda + n Theta), plus 16 ell Pi A per turn.
- Second step: for fixed x and u the test has CnL bits and <= n + CLn decreases; error C Pi C_0 L^2 n per x, that is C Pi nq L^2/sqrt(kappa) in total.
- Growth: sum of Delta Q^2 <= C C_0^2 g_T^2 n sum u^2/q^4 <= C C_0^2 with sum u^2 <= 2 f_T^2 and g_T f_T = n/q. Third product <= C. So C Pi nq/kappa in total. This is the improvement from gbar^4 to gbar^2, and it is right.
- Main terms: (1-eps)^2 * 2/n against 1/n. There is a factor 2 to spare.

**Lemma load.** U <= alpha |P| with alpha = C kappa/(K_1 L); cost <= 100 C kappa q/K_1; contents <= 5q(L+3)/Gamma <= ell; Gamma <= 11 L^13/kappa <= ell. The first sets of different services are disjoint: an element enters the load once, when its pair is closed, and leaves it at the next service.

**The lists.** b_1 = kappa q/L^3 claims per turn for each kind and each p.

| List | parameters (bits) | movement that counts | bad pairs found | allowed | rounds |
|---|---|---|---|---|---|
| (B1) | X, G: L(\|X\| + y n) | down, 1 | C L q | L^10 q | L^13/kappa |
| (B2) | the same | up, 0 | C L^2 q | L^10 q | the same |
| (B3), all blocks | the same | up, 2\|X\| + C sqrt(y) n | C L^6 q | L^10 q | the same |
| (A) | X, O: L(\|X\| + w^2 n) | up, 0 | C L q | L^3 q | L^6/kappa |
| (K), one block | X, C(k): nL | down, 3n | C L^8 s q/sqrt(kappa) | L^10 s q/sqrt(kappa) | L^13 s/kappa^(3/2) |
| (W), length 2^p | X, sigma, b: L(\|X\|+1) | up, 1 + 2\|X\| + 2^p/(C_3 sqrt(y) q) | C L^7 2^p/sqrt(kappa) for all owners | kappa q 2^p/L^3 | 2^p |

- *History:* in (B1)-(B3), (A), (K) the frozen set is an after-the-fact parameter, and its size is in the number of bits. In (W) and in all row tests after a flush the frozen set is determined by the history before sigma, and sigma <= the first turn at which the test is not 0. So the bits are as stated.
- *Pairs that become bad between two flushes:* they are never detected, and they need not be. For an open pair the inequality holds at the last completed service; from there on a row test with CL bits (or the windows (W)) carries it to time t, and D_B, D_A, D_bl bound what was closed in between. Maker may play such a pair at any moment.
- *(W):* a service of b after sigma(b,t) is still running at time t, so at most one has begun. Hence sigma is among the last two that started at times <= r 2^p. The pair is open at e + 2^p <= t, so it was not on the list. At most 12 L windows, errors 12 L * L^-5; the turn t-1 costs 1.
- *Cups:* at most 1.1q pairs, so 2.2q events per turn, for each kind separately; the lists' own claims are included.

**Lemma pay.** (c1): V-up <= n. (c2): 2(1+eps)/(1-2 eps) ln 9 = 4.396 <= 5. The selection is an interval in the order (turn, number of j), so it has CL bits per vertex and loses elements in at most 5 turns per type. Every admissible claim in the interval is selected, so E and the cut row agree. (c4): (K) gives waste >= R, a row test moves R from plays to claims (R does not decrease in T), and W <= q^2 w^2/2. Then sqrt(40*12)*5/4 = 27.39.

**Lemma hits.** Early, late and block plays cover everything: the remaining plays have both lambda and 1 - lambda >= max(w, c_5 sqrt(y)). The late plays use that the answers of different turns are disjoint. For the plays that count, kb is open at time t, so (P2) holds and chi is not cut off.

**Final case distinction.** Min of mu/max(w,y) on a grid with w down to 10^-14: .244 (y < w/4), .499, .205, .499, .499 for cases 1-4. Claimed: .1.

## 5. Powers of kappa, recomputed

C depends on e_1, K_1, c_5. "Smallest condition" is the one for the tolerance written in the text.

| Place | what is compared | smallest condition |
|---|---|---|
| Lemma count(a) | (L q n)^(1/2) <= kappa n/L^10 | kappa^2 q >= C L^21 |
| Lemma load, Gamma <= ell | 11 L^13/kappa <= kappa q/L^12 | **kappa^2 q >= 11 L^25** |
| Lemma load, own service | (C kappa/(K_1 L))^3 2q <= ell | kappa^2 <= c L^-9 |
| (P4), D_A | C L^7 q/kappa <= kappa n/L^10 | kappa^2 q >= C L^17 |
| Lemma wk, D_bl | C L^14 q kappa^(-3/2) <= sqrt(kappa) q^2/L^5 | kappa^2 q >= C L^19 |
| Lemma pay, Err from L^5/kappa | C L^5/(kappa^2 q) <= 1/L^6 | kappa^2 q >= C L^11 |
| Lemma hits, closings after sigma | C L^16 q kappa^(-3/2) <= sqrt(kappa) q^2/L | kappa^2 q >= C L^17 |
| [M] (serv) with the new ell | C L^16 q/kappa^2 <= n/L | kappa^2 q >= C L^17 |
| (gain) | 1/q <= kappa^2 | kappa^2 q >= 1 |
| (P1), D_B | C L^14 q/kappa <= c sqrt(kappa) n | kappa^(3/2) q >= C L^14 |
| (W), length of the list | C L^7/sqrt(kappa) <= kappa q/L^3 | kappa^(3/2) q >= C L^10 |
| (c2) | L^2/q <= c kappa | kappa q >= C L^2 |
| (A), length of the list | L q <= c kappa n | kappa q >= C L |
| Lemma pay, last term of (c1) | C L^2 q/s <= q^2 y/L^3 | kappa^(3/4) q >= C L^5 |
| Lemma pay (c4), Lemma wk | C L^2 q <= sqrt(kappa) q^2/L^5 | kappa^(1/2) q >= C L^7 |
| (B1), Lemma closed | L q <= c sqrt(kappa) n | kappa^(1/2) q >= C L |
| (W), first term < 1/2 | C L^7 <= sqrt(y_sigma) q | kappa^(1/4) q >= C L^7 |

No place needs a power of kappa above 2 (with q to the power 1). So kappa = L^(K_0) n^(-1/4) is allowed.

## 6. Hidden assumptions about Maker and about the budget

- Maker plays one vertex all the time, or inside a small set: Lemma sets has no lower bound on the sizes, the cup games bound every single vertex, and every bound for a row is per vertex.
- Maker returns to old vertices: sigma may be very long ago in turns. Nothing uses the time since sigma, only the number of pairs closed since then.
- Maker plays a bad pair before its list is closed: see Section 4. The statements hold for every open pair at every time, and (hyp) for e_t is all that is used.
- b is played a lot between sigma and t: y_sigma <= 8y, tolerances with y_sigma only get smaller.
- Many pairs at b closed by other claims: C'(b) does not contain them, and C(b) (which does) appears only where it helps Breaker. In (K) and in the waste the full C(k) is used; this is right, since its size is never needed.
- Budget: threats + f_t = q exactly (integers). (K2), (K3): at most (4L+2) b_1 <= kappa q/L. (K1) <= kappa q/8. With [M] together <= kappa q/2, below the integer part of kappa q. All steps claim pairs that are open at that moment, so nothing is counted twice or claimed twice.

## 7. Programs (all under 2 minutes, one core)

- `num_check.py`: case distinction, constants, size of eta, number of blocks, Lemma dyad, Lemma cup.
- `cal_check.py`: Theorem cal in 27 small real games with history dependent tests. No violation, potential <= 1.000 (allowed 41/39). This is a weak test: with these sizes X is at most 1 % of the bound.
- `step_check.py`: the one-step inequality of Theorem cal, which is sharp, on 268 524 configurations with an adversary for e_t, threats and movement: no violation. Also the algebra of the growth part of Proposition pair: identity exact, the three bounds hold.
- `game_check.py`: exact bookkeeping in 18 real games: (turn), Lemma count(b) without calibration, the split of the answers in Section 7 of [K], Lemma load(b), disjointness for (c). No violation.

## 8. What I did not check

- [M] beyond its statement, its steps, its cup and load lemmas and the uses of ell and Theta. [R] and [P] not at all. [K] does not use [R]; its one reference to [P] (cup argument for the loads) can be replaced by [M, Lemma cup], which I re-derived.
- No simulation of the whole strategy. The tolerances make sense only for astronomically large n (W5), so a simulation could not confirm the theorem.
- Whether [M] gets by with an e_1 that is also <= 10^-4/4: its order of constants allows it, I did not follow this through its proofs.
- NOTES.md was used as a guide only; I did not check its statements about BETTER.md and QUARTER.md.

sha256: fast.tex 501d85a8...9700, corner.tex 9c6f9da8...a0ad (identical with the originals when this report was written).
