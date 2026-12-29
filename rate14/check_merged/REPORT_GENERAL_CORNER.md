# Check of `upper14.tex`: general part, corner, conclusion

Checked: Sections 1–6, 8, 9 and 10 of the frozen copy `upper14_frozen.tex` (sha256 `5e09fc40…2660`). Section 7 (middle region) was read only where it uses Lemmas 6, 7, 12, 13, 14 and Proposition 15; it has its own report.
The checker is an AI agent. It did not write the text, but it checked two of the three drafts before (`rate14/check_corner/REPORT.md`).
After the copy was frozen, two sentences of `upper14.tex` were changed, both about the lower bound (see W1). Nothing else was different when this report was written.

## Verdict

**No serious error found.** Proposition 15, the loads, the services and the proof of Theorem 1 were derived again step by step, and they are correct. The uses of these statements have the hypotheses that they need.
There is 1 MINOR finding: some steps of the strategy are described with the time t*, which Breaker does not know during the game. One sentence repairs it. There are 5 WORDING findings.

Theorem 1 still depends on three things that were not checked here: Section 7, the theorem [R, Theorem 5] on rows with errors, and the computer step behind it.

## Statements

| Statement | Result | Remark |
|---|---|---|
| Section 2.1, (hyp), (free) | correct | f ≥ 1 for t < t*; at most 1.1q closed pairs per turn |
| Section 2.2, order of constants | correct, no circle | K_1 is chosen after the constants of Lemma 11, which do not depend on it |
| Theorem 4, Corollary 5 | correct | same proof as in the draft; the condition "some pair is open after the turn" is now stated |
| Lemma 6 (cups, Γ cups emptied) | correct | also tested by program |
| Lemma 7 (since the last service) | correct | M(L+4) also holds inside a running round; also tested |
| Section 4, budget of the turn | correct | q + κq/4 at most, also in turn t* itself |
| Lemmas 8, 9, 10, 11 | correct | |
| Lemma 12 (loads) | correct | the cap κq/8 is never reached before t* |
| Lemma 13 | correct | replaces three separate statements of the drafts |
| Lemma 14 (fast partners) | correct | |
| Proposition 15 | correct | see below |
| Lemmas 27, 28, Proposition 29, Lemmas 30–32 | correct | same as the draft up to names and the changes listed below |
| Theorem 2 | correct | smallest value of μ/max(w,u) on a grid: 0.207 (claimed 0.1) |
| Section 9, Theorem 1 | correct, given Theorem 3 | |
| Section 10.1, table of powers | correct | the tightest place is the size of the loads: L^25 is needed, L^26 is assumed |

## The main points in detail

**1. Proposition 15.**
- *Threats.* The sum over the threats is at least Loss(x,k) + Loss(k,x) − 16ℓΠB̄, because each of the two sets loses at most 4ℓ elements and w ≤ 2ΠB̄. The two kinds of threats are different pairs.
- *First use of calibration.* The test decreases at most n times by at most 1 (the times t_x) and by at most 3Θ/q per turn (loads). This gives n + 2nΘ. The error, multiplied by 2ΠB̄q, is CΠqL(Λ + n + nΘ), and the loads cost CΠℓnq.
- *Second use.* For fixed x the test has CnL bits and decreases at most n + CLn times. The error is CΠḡL²n per vertex x, together CΠnq·L²/√κ.
- *Main terms.* The threats give (1−4e_1)²β/n. The growth gives 2(1−ε')·β/(2n) = (1−ε')β/n. With ε' = 8e_1 the first is not smaller, since (1−4e_1)² ≥ 1−8e_1. There is no spare factor here, and none is needed. (The draft for the corner had a spare factor 2.)
- *Growth.* With z = 2(1−ε')δQ ≤ 1 we have e^z − 1 ≤ z + z² ≤ 2(1−ε')δQ + 4δQ². The sum of δQ² over all pairs is at most Cḡ² per turn, and this needs g_T f_T = n/q, as the text says. Over nq/2 turns this is CΠnq/κ.
- *The constant C* depends on B (through e^{2B}), on e_1, on the constant in CL for the selections and on the constants for the bits. It does not depend on K_1, because Θ stands in the error term.
- *Use in the corner (Lemma 31).* B = 5 by (c2); the data have CnL bits; for each type a selection loses elements in at most 5 turns; both rows are complete at time T_k. From 2(1−ε') ≥ 1 one gets e^{2(1−ε')Q} ≥ 1 + Q. All hypotheses hold.
- *Use in the middle region (Lemma 21, F3).* Π = 1; Sel = V for regular types and empty otherwise, so it never loses elements; Λ = Λ_* ≥ nL; for one x the data have CnL bits; Q ≤ (β/2)C_1² ≤ B = 3C_1²/2. The exponent 2(1−ε')Q is exactly ln Ψ. All hypotheses hold.

**2. Loads.** For t < t* the step needs at most 2ϱ·50qL = 100Cκq/K_1 claims, with a C that does not depend on K_1. So the cap κq/8 is not reached if K_1 is large. The proof for turn t uses Lemma 11 only at the time t+1 ≤ t*. At time t* itself the lemma speaks about the load at the *start* of turn t*, that is about finished turns. Every use in Sections 5, 7 and 8 is of this kind; (serv) and Lemma 23 are at times ≤ σ < t*. The largest load is at most 2ℓ + Γ or Γ + ϱ³·2q, both below 4ℓ. The step must be the last one of the turn, and it is.

**3. Services.** Lemma 13 gives everything that the drafts used: (a) the clocks since the last service (Lemmas 22, 26, proof of Theorem 3), (b) the closings since the last service (Prop. 29, Lemma 30), (c) the vertices that move in one stage (Lemma 22). In Lemma 22 the step "otherwise σ' > s_{l'}" is right: if the last finished service of k had started at s_{l'} or before, the clock of k would have grown by at most ε_0.

**4. Section 9.** κ = 2L^{K_0}n^{−1/4} gives κ²q ≥ 4√2·L^{2K_0}. The other claims, at most κq/4, fit into ⌊(1+κ)q⌋. The largest t* exists; (hyp) holds at t* by Theorems 2 and 3; if the turn t* had all its free claims and left an open pair, then t*+1 would have the same properties. So all pairs are claimed after turn t*. The reason why Maker has no triangle is correct: the third pair was a threat when the second one was played, and all threats are claimed in every turn, including the last one.

**5. Comparison with the drafts** (`fast.tex`, `corner.tex`, frozen copies in `rate14/check_corner/`). No hypothesis was lost. Changes that were found, all correct:
- one condition κ²q ≥ L^{K_0} in place of L^{2K_0} in one draft;
- fixed numbers u_0 = 10^−20, w_0 = 10^−40 in place of "small enough" (the second condition in (eta) has the value 5.73·10^−5 ≤ 10^−4);
- an explicit constant C_4 = 142 + 100·29 = 3042;
- χ grows by at most 2/(C_2√u_σ q) per turn (the draft had half of this; both ends of the play may count);
- the exponent 2(1−ε')Q in place of Q;
- a short lemma on fast partners (Lemma 14) in place of a theorem for long windows.

There are no undefined and no double labels. The numbers of the statements quoted from [P] (Section 2.2, Prop. 8), [Q] (Theorem 2, Cor. 3, Lemma 7, Prop. 9, Sections 2, 5, 8) and [R] (Def. 4, Theorem 5, Prop. 8) are right. Section 7.7 repeats [R, Definition 4] and [R, Theorem 5] correctly, with the definition of a row from [P]. The table has 19 lines, as stated.

## Findings

### SERIOUS
None.

### MINOR
**M1. The strategy is described with t\*, which Breaker does not know.** Places: Section 4.3 ("At every checkpoint s_l < t\*"), (frozen) ("T ≤ t\*"), Section 4.5 ("the end (i+1)2^p ≤ t\*"), Section 7.3 (slow system), Definition 20 in Section 7.4. At time s_l Breaker can see whether s_l ≤ t\* is possible, but whether s_l = t\* is decided only by the turn s_l itself. A strategy may not depend on this.
*Why it does no harm:* t\* matters only at the time t\* itself, and nothing is used after the turn t\*.
*Repair:* add to Section 4: "Breaker does not know t\*. He makes all these definitions at every time at which they make sense, and if a step is not defined, he claims any open pairs, at most as many as the step allows. We speak only about times t ≤ t\*, and we do not count what is flagged or listed at the time t\* itself, because it has no influence on the turns before t\*."

### WORDING
- **W1. Lower bound (Sections 1 and 10.2).** The new sentence says that the folder `lower` contains the bound with 1/250, "also proved in Lean". In fact 1/250 is proved *only* in Lean (folder `formal`); the written proof `lower/lower3.pdf` has 1/1000. Repair: "√(2n) + (ln n)/250 − C is proved in Lean; the folder `lower` contains a written proof with 1/1000."
- **W2. Section 9, "If no pair is open at time t\*, the game is over."** This case cannot occur: by the definition of t\* a pair is open after every turn t < t\*, and at time 0 all pairs are open. Repair: leave the sentence out.
- **W3. Section 1.3, what the theorem depends on.** The text says that the proof of [R, Theorem 5] uses [R, Proposition 8]. It also uses the corner theorem of [R] and several lemmas of [P]. Repair: "The proof in [R] uses parts of [P], among them the computer step."
- **W4. Similar letters.** err_𝔟 (Lemma 30) and err_v^i (Section 7); u, u_σ, u_0, u_∘ in the corner and the bold system **u** in Section 7; w, w_t(xy), 𝗐_T and bold **w**; θ as a level in Lemma 10, as the size of a block, and as a threshold in the proof of Prop. 29(b). Nothing is ambiguous where it stands. A line in the table of Section 10.5 for the last two groups would help.
- **W5. Section 2.2.** C_2, C_3, C_4 are chosen before C_1, and C_1 has a completely different role. One sentence could say so.

## What was not checked
- Section 7, except the uses of the lemmas named above. In particular the slow system, the smooth rows and the step from tuples to rows.
- The proofs of [R, Theorem 5], [R, Proposition 8] and [P, Proposition 8], and the two programs of the computer step.
- The proofs for the lower bound and the Lean files; only the statements were compared.
- The history of the problem and the literature in Section 1.
- The constants n_0, K_1 and C are not computed in the text, and they were not computed here. The strategy as a whole was not simulated: with w_0 = 10^−40 this is not possible.

## Programs
`general_check.py` (output in `general_check.log`, about 7 seconds, no failure). It checks
- the constants of Section 2.2 and (eta);
- the case distinction at the end of Section 8 on a grid with w from 10^−110 to 10^−40, with all errors at their largest values;
- Lemma 6 for n ≤ 400 and several Γ (contents at most 0.70 of the bound), and Lemma 7 also inside a round (0.60 of the bound). These are simulated games with a few ways to pour, not a proof;
- the algebra of the growth part of Proposition 15 in exact arithmetic (300 random cases);
- twelve comparisons of powers of L.

The programs for the drafts are in `rate14/check_corner/` (calibration, one step of the potential, small games).
