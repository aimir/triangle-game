# Maker–Breaker triangle game: the sharp constant √2, without banking

**Result.** The sharp constant is √2: q*(n) = (√2 + o(1))·√n. Breaker (q edges per turn, no banking) prevents a triangle on K_n
once q ≥ (√2 + ε)·√n and n is large. This matches the lower bound of Chvátal and Erdős (1978); the best published upper bound
before December 2026 was √(8/3) ≈ 1.633 (Glazik, Srivastav 2022). Lüderssen, Nießen and Rathke (arXiv 2609.38138, September 2026) have √2 for the version with banking, and call the exact value in the original game a longstanding open problem.
Full proof: `paper/sqrt2.pdf` (28 pages, one step by computer: `paper/check/`). An older and more complicated proof is `paper/sqrt2_long.pdf`.

**The theorem is also proved in Lean**, see `formal/README.md`.

**Who did this, and parallel work.** This proof is the work of Amir Sarid
([ORCID 0000-0002-8352-1500](https://orcid.org/0000-0002-8352-1500)), who directed the AI agents that wrote the proof and the Lean
code. At the same time and independently, Peter Graham proved the same theorem, also with AI models and also checked in Lean.
**Sarid pushed both proofs to GitHub before Graham's proof first appeared in its public repository, on 29 December 2026 at 01:17:34 UTC:**
the first complete written proof on 28 December at 18:20:35 UTC and the Lean proof on 29 December at 00:33:10 UTC, both to this repository, which
was private at that time. `TIMELINE.md` shows how to check this. Graham's proof is *Breaker wins the Chvátal–Erdős triangle game once the bias passes about √2·√n*,
[doi:10.5281/zenodo.25735000](https://doi.org/10.5281/zenodo.25735000) (29 December 2026).
Graham's paper also cites a preprint by S. Nesan of 27 December 2026 with the constant ≈ 1.6125.

**How far to trust this.** The proof was written by AI agents. The theorem is also proved in Lean.
**No person has checked the present text yet.** Before it is announced anywhere, an expert should read it.

**License.** Everything here is under the Apache License 2.0, see `LICENSE`. The definitions of the game in the Lean files are copied from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures), which has the same license.

The rest of this file is a log in the order of the work. Older items call √2 open; item 39 is the current state.

| File | What it is |
|---|---|
| `paper/sqrt2.pdf` (`.tex`) | **The complete proof of the sharp constant √2** |
| `rate14/upper14.pdf` (`.tex`) | **The best upper bound so far:** q*(n) ≤ √(2n) + C·n^(1/4)·(ln n)^C. Not checked by a person, and not in Lean. See `rate14/README.md` |
| `rate38/upper38.pdf` (`.tex`) | The bound before it, with n^(3/8) in place of n^(1/4). Not checked by a person, and not in Lean. See `rate38/README.md` |
| `lower/lower3.pdf` (`.tex`) | **The best lower bound so far:** q*(n) ≥ √(2n) + ln(n)/250 − C. So the error term is at least of order log n. **Proved in Lean** (`formal/TriangleGame/Lead/LogBound.lean`). The text has three pages and the constant 1/1000; it is not checked by a person. See `lower/README.md` |
| `lower/lower2.pdf` (`.tex`) | **No bounded error term is possible:** q*(n) − √(2n) → ∞. The star of Chvátal and Erdős (1978) gives √(2n−2) − 3/2, and this is exact if Breaker may save claims; so without saving Breaker does worse, by more and more. **Also proved in Lean** (`formal/TriangleGame/Lead/`). The text (ten pages) is not checked by a person. See `lower/README.md`, also for a shorter first version |
| `polyrate/sqrt2_poly.pdf` (`.tex`) | **The same theorem with a polynomial error term:** √(2n−2) − 3/2 ≤ q*(n) ≤ √(2n) + C·n^(1/2−c) with an absolute (tiny) c > 0. Not checked by a person, and not in Lean. See `polyrate/README.md` |
| `rate/sqrt2_rate.pdf` (`.tex`) | **The same theorem with an explicit rate:** q*(n) ≤ (1 + C/(ln n)^c)·√(2n). Not checked by a person, and not in Lean. See `rate/README.md` |
| `paper/check/` | Its computer step: table, two independent programs, how to run them |
| `paper/sqrt2_long.pdf` (`.tex`) | The first complete proof of √2, longer and more complicated. Items 35 to 37 speak about it |
| `simplify/` | Drafts and referee reports on the way from the long proof to the present one. See items 38 and 39 |
| `paper/theorem3.pdf` (`.tex`) | Earlier result with a different method: the constant 1.452. Builds on the strategy and lemmas of theorem 2 |
| `cert3/` | Computer-checked part of theorem 3: `certify table.txt 8 0 3 2` and `refcheck table.txt 10` (seconds, compile with `g++ -O2`), and `verify.py` |
| `paper/theorem2.pdf` (`.tex`) | The strategy, all lemmas, and the constant 1.462, with full proof |
| `paper/theorem1.pdf` (`.tex`) | Simpler version with a closed-form constant, √(1+√2) ≈ 1.5538 |
| `cert/verify.py`, `cert/cert.txt` | Computer-checked part of theorem 2: `python3 cert/verify.py` (a few seconds) |
| `checks/ref2/cert_lip.py` | Independent re-implementation of the same check |
| `checks/` | Numerical attempts to break the lemmas and the strategy |
| `src/` | Exact solver for small n, brute force, simulator |
| `fluid/` | Searches for better strategies |
| `sqrt2_prove/` | Work that led to theorem 3 and a partial result on the continuous model for √2 |
| `referee3/` | The referee's own checks of theorem 3 |
| `local/` | Continuous model for √2: notes (`REDUCTION.md`, `CLAIM.md`) and numerical tools |
| `sqrt2_refute/` | Search for a Maker win above √2 |
| `transfer/` | Can the model strategy be used in the real game? `obstacle.pdf` proves that the obvious version fails |
| `prove_P/` | `D_proof.pdf`: the local Breaker is safe in the continuous model for q²/n ≥ 2, with a referee report. The other files there are unfinished work |
| `excess/`, `hedge/`, `realgame/`, `vertexgame/` | More realistic models: a plan that beats the simple rule, repaired rules, one lemma about the real game, a failed idea. See items 11 to 14 |
| `transfer2/` | A conditional theorem: what one would have to prove to get √2. See item 15 |
| `smallcase/` | The smallest hard cases of the model, with proofs and searches. See item 16 |
| `allplays/` | Rules against all plays in the model: one theorem, and a candidate rule that turned out to lose. See item 17 |
| `attack/` | Searches for a Maker win against every Breaker answer, with controls. See item 18 |
| `link/` | Real game: first theorems at √2 for restricted Makers, and why a model rule does not carry over directly. See item 19 |
| `rulen/` | Proof that the "need first" rule loses in the model, and tests of a replacement. See item 20 |
| `link3/` | **The reduction:** a rule that wins a finite model without n gives the bound in the real game. See item 23 |
| `credit/` | **Better reduction:** a finite model that gives Breaker credit for forced claims, and still implies the bound in the real game. See item 26 |
| `starsafe/` | Why safety against every single star is not enough as a rule for Breaker. See item 27 |
| `fullinfo/` | Late and coarse information costs Breaker nothing in a simple full-information game; but that game cannot give √2. See item 28 |
| `memoryless/` | Rules for Breaker that depend only on Maker's present edges, not on their order: proved impossible below β = 2.03. See item 29 |
| `aimed/` | Transfer theorem for rules with aimed claims of any kind. See item 30 |
| `pairrule/` | The rule "answer the threats, then close pairs like the played one": a criterion on the board that would give √2 (item 31), and a proof that the rule wins the group model for every β > 2 (item 35) |
| `greedy/` | Greedy rule on the real board: what it achieves, and why the pair inequality is not enough. See item 32 |
| `blindtest/` | Computer search for Maker plans that beat the greedy rule in the group model. See item 33 |
| `calib/` | Claims that copy Maker's plays on all large sets at once, and a plan for the step from the group model to the real board. See item 34 |
| `calibcheck/` | Second reading of `calib/`, and attacks on the plan for the real board. See item 34 |
| `s1check/` | Independent referee report on `pairrule/s1.pdf`, with a second verifier that uses rigorous rounding. See item 35 |
| `board/` | Proof of the step from the group model to the real board. See item 36 |
| `boardcheck1/`, `boardcheck2/` | Independent referee reports on `board/board.pdf`, with test programs |
| `fullcheck1/`, `fullcheck2/` | Independent referee reports on the complete paper (with a third program for the computer step), and on Part II by the blind method. See item 37 |
| `finalcheck/` | Referee report on the final text and on the repairs made after the other reports. See item 37 |
| `hcheck/` | Independent referee of the reduction in `link3/`, and tests of its hypothesis. See item 25 |
| `labels/` | Rules for the finite model of `link3/`: exact answer for one group of vertices, and a proof that several groups do better. See item 24 |
| `rulem/` | A simple rule with a proof and exact limits, and wider searches against the candidate rule. See item 22 |
| `link2/` | Real game: need and randomness together, a rule that loses, and one that stops pairs of stars above √2. See item 21 |

Compiled programs are not stored. Rebuild one with, for example, `g++ -O2 -o local/bar local/bar.cpp`.

## What was tried for √2, and why it failed

1. **Mirror strategy** (free edges go uniformly between vertices like u and vertices like v). A random search found
   no attack better than a star, but there is one: Maker first raises centres b to level 1−x, then plays u at level x
   against them. Every Breaker move is then forced, and two such vertices u, u' reach q threats at level 1/2
   for every q²/n < 8/3. So the random search was misleading.
2. **Local criterion** (theorem 2). It can never give a constant ≤ √2, and numerically it stops at about 1.460.
   The loss comes from a small hedge that must already be paid at fresh vertices.
3. **What a proof of √2 would need.** In each attack examined by hand, Maker needs so many prepared vertices that
   Breaker's threat-closing edges give those vertices enough extra claims to pay for the hedging. This is a heuristic.
   Turning it into a proof needs a potential that tracks such credits globally; I do not have one.

## Later work on √2 (status: open)

4. **A purely local Breaker.** In an idealised continuous model Breaker spends each turn only on vertices of the same kind as the
   two Maker has just played, and needs no hedging. At q²/n = 2 no Maker plan found so far beats it (numerical search only).
   By hand: if every unclaimed pair j, k satisfies T_j(k) + x_k + sqrt|U_j ∩ U_k| ≤ 1, then this Breaker is safe in the model
   (`local/REDUCTION.md`). **That inequality is false**, by a very small amount (largest excess found so far: 0.00017;
   counterexamples in `prove_P/`, reproduced by `local/check_P_false.cpp`). Breaker is still safe in those examples,
   and item 10 gives a different argument for safety in the model. Carrying it over to the real game is open.
5. **Simulation of the 1.462 strategy** (`checks/sim2/`): no losses in 195 logged games plus several thousand from a search,
   n up to 12000. Its "big vertex" step was never triggered, so that step is untested by simulation.
6. **Search for a Maker win above √2** (`sqrt2_refute/`): none found in a small numerical search.
7. **Exact solver:** n = 10, q = 3 stopped after 5400 s without an answer.

8. **From the model to the real game** (`transfer/`). If Breaker treats vertices as similar when their current Maker degrees are similar, Maker
   wins for every q²/n < 8/3 (`transfer/obstacle.pdf`, Theorem 1; written by one AI agent and re-derived step by step by a second one, not checked by a person;
   only for rules that do not also close nearly full pairs). A rule that remembers the whole degree history survived every attack tried. Maker can also keep chosen pairs open that the model
   would close, so a proof in the model alone is not enough.
9. **A one-vertex lemma** (`local/LEMMA.md`): would also imply safety in the model. Not proved, and no longer needed because of item 10.
10. **The local Breaker is safe in the model for every q²/n ≥ 2** (`prove_P/D_proof.pdf`). Hand proof by an AI agent; an independent
    AI referee re-derived every step and found it correct, apart from one circular sentence that is now repaired (`prove_P/referee/REPORT.md`). No person
    has checked it. In the model no open pair ever has more than
    sqrt(2n/q²) · q threats. This is about the model only.
11. **A more realistic model** (`excess/`). In the real game Maker can pick pairs that are not typical for their kind. When the model allows this, an
    explicit Maker plan beats the rule of item 10 at q²/n = 2.0001, 2.01 and 2.02 (numerical solution of the model equations), but only for a tiny
    share of the pairs. At 2.01 a Breaker who also closes nearly full pairs with a small part of each turn can afford to remove those. Very close to 2 he
    cannot. So in this model that rule does not reach √2. Whether Maker can carry out such a plan in the real game, and whether a
    better rule stops it, is open. The proved bound 1.452 is not affected.
12. **A repaired rule in that model** (`hedge/`). A Breaker who first claims what the two played vertices need, and then random pairs at them, stops the plan of item 11 down to q²/n = 2.00005
    in every search made (at most 9 kinds of vertices). This is numerical and about the model only. There is no proof that his claims always suffice.
13. **A second model, and one lemma about the real game** (`realgame/`). The lemma (`typed_concentration.tex`, checked by two AI agents, not by a person) says that choosing untypical pairs gains Maker
    nothing beyond a bound computed from Breaker's random claims alone. So a Breaker rule that is safe in the pessimistic model of this folder should carry over to the real game, but two steps of that argument are missing.
    One rule tried there was beaten: closing nearly full pairs first loses to two stars built at the same time, up to q²/n = 2.1. The same rule without that priority was not beaten.
14. **A one-vertex relaxation** (`vertexgame/`) gives Maker too much and proves nothing.
15. **From a game without chance to the real game** (`transfer2/transfer.pdf`). A conditional theorem: if Breaker wins a certain deterministic game for a given q²/n (statement (Q) there), he wins the real game
    for every larger q²/n and all large n. So √2 would follow from (Q) for all q²/n > 2. This does the two steps missing in item 13, but for a different and larger game with one state per vertex,
    not for the model of `realgame/`. (Q) is proved only for q²/n > 2.136, where the bound was known already. Written by one AI agent and re-derived by a second one, not checked by a person.
16. **The smallest hard cases of the model** (`smallcase/`). In the model of `realgame/` (not in the real game) Breaker is proved to win for every q²/n > 2 in three cases: (a) Maker builds several stars at once
    on one bulk, with any sizes, if Breaker knows which set is the bulk and the stars are never joined to each other; (b) Maker first plays inside a set of any size and then builds small stars; (c) any play at all, as long as
    at least 92.5% of the vertices are treated alike and no edge is played among them. Case (c) includes the two simultaneous stars that beat the earlier rule. Large special sets are open: the rule of (c) itself fails when they have mass .8.
    Written by one AI agent and re-derived by a second one, not checked by a person.
17. **All plays in the model, up to a point** (`allplays/`). In the model Breaker is proved to be safe for every q²/n > 2, against every way of playing, until Maker has joined a fraction 1e-5 of the vertices to
    q/100 others each. Breaker is told nothing and nothing has to be treated alike; the price is that the fraction is tiny. After that point nothing is proved. A rule without parameters ("need first": the vertex
    of lower degree gets only what keeps it as closed as in a single star, the rest protects the other vertex) is proved to keep every degree below q, but not to stop triangles. It **loses** in the model,
    see item 20. Earlier searches could not see this because they ignored very small sets. Seven other simple rules lose when several sets are large. Written by one AI agent and re-derived by a second one, not checked by a person.
18. **Looking for a Maker win against every answer** (`attack/`). Undecided. In the model, at q²/n = 2.02, Maker makes one large play in small steps and may launch any of nine star attacks after each step; Breaker does not know which.
    For all 55 choices of the set sizes tried there is a Breaker answer that does as well as against a single star. That is numerical, for three large sets, one value of q²/n and one step size. The deterministic game of item 15 lets Maker
    make one vertex look more closed than it is; Breaker can bound the real threats there, so this is a gap in the argument and not a known Maker win, but it is not repaired yet.
    *Correction:* this test is weaker than it sounds. Its star attacks play almost only on the largest of the three sets, and such stars become dangerous only well below q²/n = 2 (in 11 of 14 cells checked Breaker survives them even at 1.6). See item 25.
19. **First results at √2 in the real game, for restricted Makers** (`link/`). For every fixed q²/n > 2 and large n: (a) Maker has no triangle in the first c·n^1.5 turns, a constant share of the game, where c depends on
    q²/n and goes to 0 at 2; (b) if all of Maker's edges touch a set of at most n/10 vertices that Breaker knows, Maker never gets a triangle. In (b) 2 cannot be lowered: below it a single star wins. The full
    problem is (b) with the set of all vertices, so this does not improve 1.452. The tool is a lemma that lets Breaker spread his free claims in any prescribed way, for very many sets of pairs at once. It is also proved that the obvious way to carry a model rule over
    to the real game (group vertices with a similar history, claim at random inside groups) fails below q²/n = 8/3. Written by one AI agent, checked line by line by a second one, not by a person.
20. **The "need first" rule loses, and a candidate to replace it** (`rulen/`). Proved in the model: for q²/n from 2 up to 16/7, five plays beat the rule of item 17. A small set reaches a high degree only as the lower end, so
    the rule never spends claims on it, and two stars on its two halves then win. The replacement puts a fixed share (40%) of the free claims on the pair just played and spreads the rest over both ends. A search that beats the old rule
    from random starts in 90 seconds gets the danger to .67 against the new one (1 = Maker wins), but that search sees only one kind of pair, the general search is weak, and nothing is proved about the new rule.
21. **Two obstacles between the model and the real game** (`link2/`). Proved in the real game: (a) claims can be random and still go where they are needed. (b) But if the claims of a quickly raised star go to the vertices that
    need them most, Maker wins for q²/n below 8/3. (c) If they go to vertices with the same history as the one just played, then for every q²/n > 2 two stars are no better than one, even if Maker hides which half of a group he is
    using and Breaker finds out late. (c) holds for a known set of centres, for neighbours of small degree, and up to O(n ln n) exceptional pairs. Plays among ordinary vertices are not covered, and there is no link yet to a winning model rule.
22. **A simple rule with exact limits** (`rulem/`). In the model: all free claims of a play go to the end of higher degree and close its most open pairs first. Proved for 2 < q²/n ≤ 3, for sets of any size and number: Maker cannot win
    as long as every vertex either stays below degree p·q with p < 1/2, or gets only a tiny part of its degree from plays in which the other end was the higher one. Both limits are exact for this rule: beyond either of them there is a Maker plan of
    three or four plays. Rules that serve both ends (the candidate of item 20 and a variant) were not beaten, but wider searches push the danger to about .75 for the candidate (1 = Maker wins), and nothing is proved about them.
23. **From a finite model to the real game** (`link3/`). Proved: if Breaker has a winning rule in a certain finite model for a value β, then q*(n) ≤ (√β + o(1))·√n in the real game, against every Maker. n does not occur in the model.
    So √2 would follow from a rule for every β > 2. The model is harder for Breaker than the one used in items 16 to 22: he can aim his claims only at a bounded number of groups of vertices, and a vertex changes its group rarely and with
    a delay that Maker chooses. This settles two of the four open points of item 21: the exceptional pairs, and threats that exist in the model but not on the board. **No new bound follows yet:** a winning rule is known only for β > 4,
    which is the old bound 2√n. For 2 < β ≤ 4 the condition is open, and it could be false near 2 even if √2 is the right constant; a first version of it was false.
24. **First rules for the finite model** (`labels/`). Item 23 asks for a rule in a finite model for a value β. Proved, partly with exact computer checks: if all vertices are treated as one group, a rule exists for β > 3.085 and none for β < 2.97
    (numerically the border is 3.026). With finitely many groups a rule exists for every β > 2.92, so several groups are better than one. Through item 23 this gives only 1.709·√n, which is weaker than 1.452·√n. The reason is known: the finite model
    gives Breaker no credit for the pairs that he is forced to claim, and Maker can use this by playing inside many small clusters. Where the limit for many groups lies is open, between 2 and 2.92. Two ways on: a better rule in the model without credit, or a version of item 23 with credit.
25. **Second opinion on the reduction** (`hcheck/`). A separate AI agent tried to break the proof of item 23 and found no gap (three remarks on wording). It then looked for a Maker win in the finite model for q²/n slightly above 2. None was found and none is excluded.
    The dangerous feature is the missing credit for forced claims. Proved for very small plays only: at q²/n = 2 the lost credit is always smaller than what Breaker gains from the pairs he has closed. For large plays there is a new exact star test with two sets of vertices, in which the star may go through
    all sets in any order: Breaker's margin was never below that of the empty board in 75 single plays and 7 longer searches. The same search beats a weak rule in seconds, so it can find wins, but it knows only two sets.
26. **A better finite model** (`credit/`). The model of item 23 gives Breaker no credit for the pairs he is forced to claim, and known rules become much worse in it. The new model gives this credit in his budget: a forced claim costs him one claim, but it also closes a pair at both of its ends. Proved: a winning rule
    in the new model for a value β still gives q*(n) ≤ (√β + o(1))·√n in the real game. Also proved: the criterion behind the bound 1.462 is a winning rule there, so nothing of that bound is lost (in the model of item 23 only 1.709 was reached). No new bound follows yet. Credit cannot simply be given everywhere:
    if the number of threats at a pair is also counted with credit, there are positions in which Maker has more threats on the board than the model says, at a constant share of all vertices. √2 now needs a rule for this model for every β > 2.
27. **Safety against single stars is not enough** (`starsafe/`). A natural plan for √2: Breaker always keeps a position in which no single star can win. Proved in the model: this plan fails for every β ≥ 2. There is a position that is safe against every single star, and one play after which some star wins,
    whatever Breaker claims. The play helps two stars at once, but Breaker is paid only once. **This is not evidence against √2:** Breaker must have played badly to get into that position, and the same thing happens for large β, where Breaker is known to win. So a winning rule must also control what the two ends of an open pair need together.
    Also numerical: the rule "always answer the most dangerous star" loses for β up to about 2.14, because it never closes the pair that is being played, while the rule "claim only on the played pair" loses because it looks at nothing else. A half-and-half mix was not beaten at β = 2.05, but the values had not settled as the steps got finer.
    The proof was written by one AI agent and re-derived by a second one, who corrected an error in a side result. No person has checked it.
28. **What a rule for √2 must be able to do** (`fullinfo/`). In the model of item 26 Breaker sees the vertices only in groups and with a delay. Proved: for a simple game with full information, in which each vertex has three numbers, this costs him nothing: a winning rule there for a value β0 gives the bound of item 26 for every β > β0.
    It also brings the bound 1.452 into this setting. But proved as well: in this simple game Maker wins for β = 2.00001, so it cannot give √2, and neither can the method behind 1.452. Maker's plan uses two tiny stars. In the simple game a claim at a vertex falls on all its partners alike, so Breaker cannot close the few pairs between the two stars.
    So a rule for √2 must **aim**: it must close pairs between two heavily played vertices faster than other pairs. A second transfer theorem allows some aimed claims, but only of the opposite kind; for the kind that is needed the transfer is open, and the obstacle is described exactly.
    Written by one AI agent, re-derived by a second one without finding a gap, not checked by a person.
29. **Breaker must use the order of the plays** (`memoryless/`). Proved: a symmetric rule that depends only on Maker's present edges cannot work below β = 2.030, whether or not forced claims are credited. A linear program agrees (infeasible at 2.03, feasible at 2.032). This closes a direction that had looked good for two large sets of vertices.
30. **A transfer theorem for aimed claims** (`aimed/`). The obstacle named in item 28 is removed: a rule with aimed claims of any kind in a full-information game gives a bound for the real game. Written by one AI agent and re-derived by a second one, who found no gap in the main theorem (`aimed/REFEREE.md`); no person has checked it. The second reader found one false side remark, now corrected: rules without memory cannot give √2 through this theorem either, because of item 29. It gives no new bound, because no winning rule near β = 2 is known for that game.
31. **The simplest rule, with credit** (`pairrule/`). Breaker answers the threats and closes pairs of the same kind as the played one; forced claims count as closed pairs. In the model with fixed groups the searches find no plan against it: at β = 2.02 and 2.004 the worst value stays at that of a single star, while the same search beats the rule at once if forced claims earn no credit.
    Behind this seems to be one inequality for each pair of vertices: (number of vertices open to both) ≤ n − qS + S²/2, where S is the number of threats at the pair. Proved: if Breaker can keep it on the board for every β > 2, up to an error δn, then √2 follows. Not proved: that he can. In the model with groups the inequality is false for 2 < β < 2.0516 (`pairrule/pair.tex`, Theorem 1), by amounts too small for the first search to see, and very close to β = 2 they exceed the error that a win could tolerate. The violations are at pairs with few half-triangles, which are not dangerous by themselves. A win only needs the inequality at pairs that are already halfway to danger; that is open (item 35 proves the win in the model in another way, without this inequality). The rule itself has not been beaten. It knows Maker's groups in advance, which Breaker does not in the real game; a greedy rule that never uses the groups was not beaten either, in a much smaller search.
32. **Greedy rule on the real board** (`greedy/`, proved by one AI agent, re-derived by a second one, one theorem only in outline; no person has checked it). A Breaker who answers all threats and then always claims the pair that lowers a fixed potential most does as well as any rule that is analysed with the same potential, without knowing Maker's groups, provided the values do not jump from one turn to the next. Examples: this gives simple complete proofs for β > 8/3 (the bound of Glazik and Srivastav) and for β > 4. Negative result: the pair inequality of item 31 together with the degree inequalities cannot give √2 on the board, whatever β > 2 is: there are legal positions that satisfy all of them and from which Breaker cannot keep the pair inequality. So a proof of √2 along this way needs a potential that remembers more about the position. No new bound.

33. **Attempts to beat the greedy rule** (`blindtest/`, numerical only; the main cases were replayed with a second program). In the idealised model with groups of vertices, a search over about 850,000 Maker plans (up to 14 groups, β = 2.005 to 2.2; most of the plans vary only the sizes in two fixed patterns) found none that beats the rule "claim almost only the best pairs". Every excess over the simplest plan went to 0 when the rule was run more finely. Two weaker forms of the rule do lose: spreading the claims roughly in proportion to their value (exponents 4 and 10 at β = 2.02 and 2.05), and giving extra weight to the endangered pair itself (at β = 2.05). So a proof has to use that the claims go almost only to the best pairs. This is evidence, not a proof, and a better plan may exist, most likely near β = 2.

34. **Calibrated claims** (`calib/`, proved by one AI agent, re-derived by a second one, who found no error and added a version for tests that change with time; no person has checked it). In the group model Breaker knows which vertices belong together; on the real board he does not, and Maker may split a group late. New theorem for the real board: Breaker can make his free claims so that at every time, for all pairs of large vertex sets at once, also for sets that show up only later, the number of claims between the two sets is close to the number that the pair rule of item 31 would have made. For single vertices this holds with at most a constant times q exceptions. This removes the obstacle "late splitting" on large sets. `calib/NOTES.md` has a plan how to carry a win of the pair rule in the group model over to the real board. The plan is not a proof. The second reader (`calibcheck/`) tried to beat it with Maker strategies: none wins, but one step of the plan is false as written, because a single vertex that Maker plays very fast can escape the tests for a while. A repair is sketched there. No new bound.

35. **The pair rule wins the group model for every β > 2** (`pairrule/s1.tex`, computer-assisted proof by one AI agent, checked line by line by two others; no person has checked it). This is the statement that the attempts in items 20 to 33 were missing. In the model with groups of vertices, Breaker answers all threats and spends the rest of his claims on pairs like the one just played. Then the number of threats at any pair stays below q by a fixed fraction, for every Maker plan and any number of groups, as soon as β > 2. The fraction depends only on β and goes to 0 as β goes to 2, as it must.
    The proof assumes the claimed safety margin up to some moment and shows that it cannot fail at that moment. The margin itself limits how often Maker can hit the same pairs again, and this makes repeated hits cost him enough, at a rate that does not depend on β. Two corner cases are done by hand. For the rest, the question is reduced to functions of two variables, and a program checks 99 cases with a list of numbers that is part of the proof (`s1all.cpp`, `s1cert_all.txt`, about 15 seconds). The program uses ordinary floating point with a safety allowance. An independent referee (`s1check/`) re-derived every step without finding a gap and confirmed all 99 cases with a separate program that rounds rigorously.
    In the group model Breaker knows the groups in advance. The step from there to the real board is item 36.

36. **From the group model to the real board** (`board/board.pdf`, written by one AI agent, read line by line by a second one). Theorem: if Breaker's pair rule wins the group model for a value β, then q*(n) ≤ (√β + o(1))·√n in the real game. Two independent AI referees (`boardcheck1/` for the strategy and the tests, `boardcheck2/` for the limit and the comparison) re-derived every step. They found no fatal error. One inequality was wrong at a single index and harmless, a few sentences were too loose; all of this is repaired in the text. No person has checked it.
    Idea: Breaker chooses his free claims so that they imitate Maker's own graph on all large sets of vertices (item 34). For large n the game then looks like the group model, except that Breaker does at least as well as there. A small part of his claims is kept for repairs: pairs of two vertices that are both played very fast, vertices where the imitation has failed, and pairs that suddenly become dangerous. The comparison with the model gives Breaker a small fixed profit in every step, and this profit pays for all errors, however many groups there are.
37. **Both parts together: q*(n) = (√2 + o(1))·√n** (now `paper/sqrt2_long.pdf`, 27 pages). Items 35 and 36 in one text, with an introduction. Two more AI referees checked it without seeing the earlier reports. One went through the complete paper (`fullcheck1/`; verdict: proved, after one formal repair, which is made). The other saw only the statements of Part II, proved each one alone, and then compared with the printed proofs (`fullcheck2/`; all statements confirmed, one wrong sentence in a proof, repaired). A last referee checked all later repairs in the introduction and in Part II, and read Part II once more (`finalcheck/`; verdict: proved as it stands, Part I taken as given; the changes made after that are wording only, see the note at the end of that report). The computer step was confirmed by three programs written independently of each other: `pairrule/s1all.cpp`, `s1check/verify.cpp` (rigorous rounding) and `fullcheck1/check3.cpp`. To repeat it: `g++ -O2 -o v s1check/verify.cpp && ./v pairrule/s1cert_all.txt` (about 11 seconds). The proof gives no usable bound for how large n must be. No person has checked it.

38. **Draft of a simpler proof** (`simplify/v2/sqrt2.pdf`, 27 pages; **draft, replaced by item 39**). The whole proof now follows one inequality for the number of free claims, with a simple function in place of the piecewise linear one.
    Part I is new: four short facts about one vertex, the critical case by hand, the rest by a table in an appendix. Part II applies this inequality directly to the limit of the board. The hypothesis (H_β), the comparison with finite plans and the sampling lemma are gone.
    Two AI referees re-derived one part each and found no serious error (`simplify/ref1/` for Part I, `simplify/ref2/` for Part II; each folder has the text they read). A last check of the changes made after their reports found no serious error either (`simplify/v2/report_final.md`). The computer step is confirmed for all 19 lines by the referee's program (`simplify/v2/check/second/`); the author's slower program (`check/first/`) confirms lines 1 to 18, but for line 19 it stopped without a decision after 400 million boxes, because the margin of this line is very thin.
39. **Simpler proof, without a limit** (`paper/sqrt2.pdf`, 28 pages). This is the current version. Part I is one inequality for two rows, proved from four facts that are added up with multipliers (table with 19 lines). Part II of item 38 took a limit of graphs and used measure theory; now it stays on one board. The vertices are divided into finitely many classes, and the averages over the classes give the rows of Part I. The idea for this comes from `formal/part2/finite.pdf` on the branch `formal-verification`.
    Further simplifications: a row in Part I has finitely many blocks of equal plays, and random partners are gone; all slowly growing sequences are gone; Breaker's steps (3) and (6) are simpler; the proofs of the load lemma and of the pair inequality are much shorter. In the table the bounds of lines 16 to 19 were raised by 0.00025, so that their margins are not so thin; both programs confirm all 19 lines (`paper/check/`).
    Three AI referees read this version. The first two divided it (Sections 2 to 10 with the appendix, Sections 11 to 15), and the third one checked the corrections and read the whole paper once more. None of them found a serious error. Reports: `paper/check/`. After the last report only its small corrections were made, and Lemma 14 is now stated for sets instead of functions.

**Status of the proofs.** All proofs here were written by AI agents. No person has checked them. The method of theorem 3 cannot reach √2 (numerically it stops near 1.451).
