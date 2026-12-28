# Trying to beat Breaker rules that do not know Maker's groups

Everything here is NUMERICAL (floating point simulation of the group model of pairrule/pair.tex, Section 1). Nothing is proved. Written by an AI agent.
beta = q^2/n, h(s) = s - s^2/2, zeta = sqrt(1-2/beta). Star value: S = 1 - zeta. S - 1 of a single star: 2.02: -.0995, 2.05: -.1562, 2.1: -.2182, 2.2: -.3015.
Violation of (T) at a pair: viol = W - 1 + beta h(S). S = 1 needs viol >= beta/2 - 1 (.01 at 2.02, .025 at 2.05, .05 at 2.1).

## Programs
* bsim.h: own simulator of the greedy rule. replay.cpp: one plan at several steps. hunt.cpp: search. mk.sh compiles.
* Two errors of the integrator that were found and removed (the first one is also in pairrule/blind.cpp):
  1. Midpoint steps: if the half step closes a small pair completely, the middle state gives it no claims, so after the full step the pair is still open, just above the threshold, for ever.
     plan_bip at step .01 gave S-1 = +1.87 this way. Now plain Euler steps that spend exactly beta(1-S)dD and close linearly.
  2. Rounding makes H unsymmetric and this error grows fast. H is made symmetric after every step.
* Check against blind.cpp (RULE=100, exponent 30, eta .003, step .0005): 24 random plans, 4 to 9 groups, beta 2.05: equal to about .001 where blind.cpp also sees the largest S.
  blind.cpp looks at S only at the end of each play (except pairs just played); here S is recorded at every step, so values here can be larger.

## Lag of the rule
The weight m_a m_b exp(viol/eta) ignores pairs of two tiny groups until viol is about eta*log(1/m). This is a defect of the parameters, not of the idea.
TH=1 uses exp(viol/eta) without masses (a shift of eta*log(1/m)); for eta -> 0 both are the same rule. TH=1 is much better at the same eta.
* Single precision (used in the search) is good enough for eta >= .001. Below that rounding can act like a violation (CORRECTED: first written as .0005; a plan with 4 groups, two of mass .001, gives viol +.00157 in float and +.00007 in double at eta .0005, step .003) (example: a plan with 11 tiny groups showed +.009 at eta .00005 in float, -.0008 in double). All final checks are done in double.

## First observations (OLD, before the overflow fix described below; beta 2.05 and 2.02, some 10^5 plans, 4 to 14 groups, up to 30 plays)
* Largest viol found at a pair with S >= .5: about 2 to 10 times eta, for eta = .003, .002, .001. The same plans replayed with smaller eta give proportionally smaller values, down to 0. So everything found so far is lag of the rule.
* The plans that violate (T) for the pair rule (plan_viol_20005, plan_viol_2005, plan_star8) do not violate it for the greedy rule: largest viol over all pairs 2e-5 at eta 1e-5, proportional to eta (pair rule: 7e-5, 5e-5, ~0).

## Third error: overflow (found late; affects all searches made before the fix)
The rule divides V by its largest value over open pairs (H > thr) and takes the 30th power. A pair with 1e-9 < H < thr can have a much larger V; then the power overflows (float: ratio about 20), the state
becomes NaN, and because every comparison with NaN is false such a run was counted as "no danger". Now the ratio is capped at 1, and every run stops and is counted if a non finite number appears.
How often (old rule, same seeds): 0 of 300 random plans (beta 2.02, 2.1; float and double), but inside the search 6 of 2840 evaluations at 2.02 and 56 of 4101 at 2.05 (eta .002).
=> The searches marked OLD below (about 4*10^5 evaluations) had blind spots of this size. They are not used as evidence for "no win"; the searches marked NEW were made after the fix.

## OLD searches (greedy rule, before the fix)
* OBJ=1 (viol at an open pair with S >= .5), TH=1, eta .002, K <= 12: 2.02: 51292 evaluations, best .00496. 2.05: 49171, best .00652 (.0108 at eta .001, .0045 at .0005, -.0008 at .0001 and .00005 in double): lag only.
* OBJ=3 (viol with both halves of S >= .1): 2.02, eta .001: 45671 evaluations, best -.00454; feedback Maker (climb) 107064, best -.00432.
* Late splitting by hand (gen_late1.py, then numeric optimisation, 51465 evaluations, 2.05, eta .0005): best viol at the pair (a,b) -.0033. Breaker does put b's claims into J2 where b never played (H_bJ2 about .13, H_bJ1 about .62), as intended.
  What stops the plan: (a,b) is closed at once when both are tiny and active; (K,b) and (a,K) close quickly when K is tiny; if a also plays in the clique its own loss lowers viol_ab.
* gen_late2.py (several stars K_i on parts of J2; 2.02, eta .0003, 10899 evaluations): best -.0029. Same obstacles.

## Failed attempt: prep.cpp, "a plays a set of prepared stars" (numbers withdrawn)
Idealised start: r finished stars K_i (level 1 - zeta, partners J_i), closed to the bulk, K_i-K_j and K_i-a open, a fresh; then a plays the K_i against the rule. First output looked dramatic
(S-1 from -.0995 to -.032 at 2.02, and "inf" for other settings). Both are artefacts of the start position, not wins:
* the start violates (T) before a plays: viol(K_i,a) = r m_K + m_a = .0155 for r=5, m_K=.003 (a win at 2.02 needs only .01); .0241 for r=8;
* the optimiser could make J_i lighter than K_i, so that a vertex of J_i had degree 3.8 and S > 1 at once (the "inf").
Such a position cannot arise if Breaker keeps (T), so it says nothing about the rule.

## NEW: positive controls (after the overflow fix)
The search must find wins where they exist. Against the three local blind rules (blind.cpp rules 1, 2, 3; tau .3; eta .003), free search, OBJ=0, 70 s each, K <= 10, beta 2.05:
all three lose, after 4257, 1543 and 2296 evaluations. S passes 1 (afterwards Breaker has no free claims and S grows to 40 - 50). In double precision at steps .01, .0025, .0005: S-1 = 52.375, 52.373, 52.372 (rule 1); 42.015, 42.021, 42.023 (2); 49.681, 49.687, 49.688 (3).
The same three plans against the greedy rule (eta .001, step .0025): S-1 = -.165, -.160, -.163, i.e. below the star value -.156.

## NEW: position of greedy.tex, Theorem "bad", as a target (gen_bad.py, hunt FAM=8)
That theorem gives a legal position with (T) at all pairs from which no Breaker can keep (T). It arises when Breaker plays badly; the question here is whether Maker can force something like it against the greedy rule.
Hand-made versions: the greedy rule never closes B completely to Q unless B x Q was played, and then the pair (i,B) has lost much more than needed. Tiny-tiny plays (i x L) are cut at once.
* Numeric optimisation of masses and amounts for this structure, aimed only at the pair (i,B), 2.02, eta .0005, 55 s for each of 7 play orders (7 groups, about 2.4*10^5 evaluations): best viol -.0008 to -.0020. Never positive.
* gen_gadget.py: B is separated from Q by FORCED claims (R x Q stars, then B x R). This does close B-Q for the price expected. After optimisation viol(i,B) = +.0009 / +.0010 at eta .0005 (4*10^4 evaluations each),
  but -.0002 at eta .00005 in double precision: lag again.
* Lag hides the signal, so hunt has now EXT=1: it maximises min(b, 2b - a), a = viol at eta, b = viol at eta/2 (removes the part linear in eta).
* All 8 variants of gen_gadget.py (4 play orders, S >= .2 or .5 at the pair, about 2.65*10^5 evaluations, 6 groups): best .0009 - .0012 at eta .0005, and -.0002 to -.0003 at eta .0001 in double. (T) holds, but only just.
* First EXT version exploited the step error (.0113 at step .05, -.0013 at step .003); now an improvement must also hold at a quarter of the step.
* Largest S, OBJ=0, 2.02, eta .002, K <= 14, 22 restarts, 35819 evaluations: S-1 = -.0829 (star -.0995). Same plan: -.0993 at eta .001, -.1108 at .0005 and .0002. Lag.
* Withdrawn: a first EXT=1 run in single precision (2.02, 22 plays, 4 groups) reported +.0016. It was rounding error: in double viol = .00007 at eta .0005 and -.00005 at eta .00002. EXT runs are now made with huntd (double).
* Largest S, OBJ=0, 2.05, eta .002, K <= 14, 48 restarts, 50358 evaluations: S-1 = -.1447 (star -.1562).
* Largest S, OBJ=0, 2.1, eta .002, K <= 14, 51 restarts, 47468 evaluations: S-1 = -.2115 (star -.2182). Best plans of the three OBJ=0 searches replayed (double, step .0125) at eta .002, .001, .0005, .0002:
  2.02: -.0833 -.0993 -.1108 -.1108 | 2.05: -.1458 -.1597 -.1612 -.1617 | 2.1: -.2115 -.2197 -.2213 -.2216. All end below the star value (-.0995, -.1562, -.2182).
* EXT=1 in double (eta .001 and .0005, S >= .5, K <= 12, 22 plays): 2.02: only 3 restarts, 4682 evaluations, best -.0006. Slow (about 90 ms per evaluation), so this is a thin test.
* EXT=1, late splitting family (FAM=0, S >= .4, 2.02, 2232 evaluations): +.0009, but the largest viol over all pairs of that plan is .0024, .0016, .0005, .00018, .00008, .00003 at eta .001, .0005, .00025, .0001, .00005, .00002: lag.
* EXT=1, double, 2.02, 240 s each: FAM=7 (late splitting, second version) 4337 evaluations, FAM=8 (Theorem "bad" as target) 2927. Values .0008 and .0010 at eta .001. Replayed: FAM=7 plan .0011, .0001, -.0003 at eta .001, .0002, .00005;
  FAM=8 plan .0011, .0005, .00009, .00003, .00001 at eta .001, .0002, .00005, .00002, .00001 (steps .0125 and .003 agree): lag. EXT=1, 2.05, 7223 evaluations: best -.0005. EXT=1, OBJ=3, SM=.05, 2.02: about 4500 evaluations, best -.0010.
* Feedback Maker (climb, after the fix), OBJ=1, eta .001, 200 s: 2.02: 118 restarts, 32917 evaluations, best .0015 (about 1.5 eta).
* Controls at 2.1 and 2.2 (70 s each): rules 1, 2, 3 lose at both values (1311 to 3941 evaluations); S-1 at steps .01 and .0025 agrees to .05.

## NEW: the exponent of the rule matters, and not as lag (greedy rule with claims ~ H*V^pw)
Searches with OBJ=0, eta .002, K <= 11, 90 s each:
* pw = 4 LOSES: 2.02 (S-1 = +42.40, 2660 evaluations) and 2.05 (+42.36, 2016). The 2.05 plan in double: +42.38 at steps .01 and .0025, +42.44 at eta .0005, +42.45 at eta .0001.
* pw = 10 LOSES: 2.02 (+35.54, 1598 evaluations): in double +35.625, +35.626 at steps .01, .0025, +35.62 at eta .0005, +35.61 at eta .0001. 2.05 (about 1000 evaluations): +7.82 at step .0025, +7.83 at eta .0005, +7.79 at eta .0001.
  (At step .01, eta .002 that 2.05 plan gives -.011 only: near the edge, but the finer steps and smaller eta all say loss.)
* So these losses converge in step and do NOT go away for eta -> 0: a real defect of a small exponent, unlike the lag above.
* The same three plans do not beat pw = 20, 30, 60, 100: S-1 between -.1136 and -.1196 at 2.02, between -.161 and -.172 at 2.05.
* Refuted guess: "a tiny target loses its claims to a large mass of pairs with slightly smaller V, so smaller masses should beat pw = 30 as well". Multiplying all masses < .02 by .1, .01, .001, .0001 makes the plans weaker:
  already at .1 they do not beat pw = 10 any more (S-1 = -.040 at 2.02, -.156 at 2.05), and pw = 30 stays below or at the star value. The mechanism is not understood.
* Continuation in the exponent (each search starts from the last plan; 2.02, eta .002, 75 s each, OBJ=0): S-1 = +34.9 (pw 12, 601 evaluations), +27.2 (14, 1298), -.005 (17, 3646), -.061 (20, 9690), -.077 (25, 8784). Replayed in double:
  pw 14: +27.3 at eta .002 (step .0025), but -.058 at eta .0005 and -.072 at .0001 (viol +.0062). pw 17: -.0057, -.076, -.082 (viol +.0047). pw 20: -.061, -.092, -.099 (viol +.0016). pw 25: -.079, -.101, -.109 (viol -.0003). Star: -.0995.
  So pw 14 is shown to lose only at eta .002, not in the limit; a violation of (T) that is not lag remains for pw <= 20 and shrinks as pw grows.
* Direct term (gam = .1, pw 30): LOSES at 2.05: +16.681 at eta .002 (steps .01, .0025, .0005), +16.684 at eta .0005; at eta .0001 not (-.132), but viol = +.0088 there. gam = .3 loses too (eta .0005). gam = 0, .01, .03, 1: no loss on this plan (-.160, -.159, -.157, -.208).
* pw = 100, OBJ=0, eta .002: 2.02: 4540 evaluations, -.0866. 2.05: 5276, -.1515. No loss (lag above the star value).
* Small-eta tuning (double, eta .0004, masses and amounts only, start from the continuation plans, 150-200 s each):
  pw 20, 2.02 (2494 evaluations): viol at S >= .5 = .0040, .0022, .0020, .0020 at eta .0004, .0001, .00003, .00001 and S-1 = -.0959 at eta .00001, above the star value -.0995: (T) FAILS in the limit for pw 20 (no win: that needs .01).
  pw 20, 2.005 (2296): largest viol over all pairs .0054, .0028, .0025 at eta .0004, .0001, .00004; no win. pw 14, 2.02 (only 630): S-1 = -.057, no win.
  pw 30, 2.02 (4260): .0015, .0000, -.0002, -.0002; pw 30, 2.005 (4608): .0017, .0000, -.0002, -.0002 (S-1 = -.0623, star -.0499): lag only.
* Mass weights m_a m_b (TH=0), masses down to 1e-6, eta .003, 2.02, 7609 evaluations: S-1 = -.0622. Larger lag, but no loss found: the expected "pure parameter defect" was NOT demonstrated by this short search.
* answer.cpp on the best 2.02 plan (pw 30, eta .001): greedy start -.1154 at the coarse step; optimised with knowledge of the plan (9133 evaluations) -.1012 at fine steps. Knowing the plan does not help Breaker here. From "all pairs alike" the optimiser stays at S-1 = +1.66 (bad local optimum).
* Third step size (.0005, double, eta .002): pw 4, 2.05: +42.387; pw 10, 2.02: +35.627; pw 10, 2.05: +7.819. pw 4, 2.02: +42.440, +42.443 at steps .01, .0025. The final 2.05 search for pw 10 reached +39.9 (1834 evaluations).
* Continuation at 2.05 (eta .002, 75 s each): S-1 = +27.1 (pw 12), +16.0 (14), -.099 (17), -.128 (20), -.143 (25). pw 14 in double: +16.017 at eta .002, but -.070 at eta .0002 (viol +.022). With pw 30: -.0810 at 2.02 (11188 evaluations), -.1475 at 2.05 (14594).
* Control 2.2, pw 30, eta .002, 24 restarts, 15526 evaluations: S-1 = -.2983 (star -.3015).
* EXT=1, K <= 7: 2.02: 16911 evaluations, best +.0005 (replayed: viol .00055, .00021, .00002 at eta .001, .0002, .00005: lag). 2.05: 12839 evaluations, best +.0002.
* Feedback Maker: 2.05: 34369 evaluations, best .0011; 2.1: 30575, best .0009 (eta .001).

## Files
plan_ctl_rule1..3 (beat the local rules, 2.05, eta .003), plan_pw4_205, plan_pw10_202, plan_pw10_205, plan_pw14_202, plan_pw14_205 (beat the greedy rule with that exponent, eta .002), plan_pw20_202 (viol that is not lag, no win),
plan_gam_205 (beats pw 30 with direct term .1), plan_s0_* (largest S against pw 30), plan_gadget, plan_late1, plan_late2 (hand-made ideas, optimised, no danger), plan_a02, plan_a05 (OLD searches).
Check a win:  sh mk.sh DIR;  TH=1 H1=.0025 DIR/replay plan_pw10_202.txt 2.02 .002 100 10     (arguments: plan beta eta rule pw gam)
              TH=1 H1=.0025 DIR/replay plan_gam_205.txt 2.05 .002 100 30 .1

## Summary
* Size of the NEW searches against exponent 30 without direct term: about 8.5*10^5 evaluations, of which 5.05*10^5 only change masses and amounts in two fixed structures (gen_bad, gen_gadget). OLD: about 4*10^5, not counted.
* Exponent 30 or 100, no direct term: no win found at 2.005, 2.02, 2.05, 2.1, 2.2. Every S above the star value and every violation of (T) was lag (goes to 0 with eta).
* The rule is NOT robust in its parameters: exponents 4 and 10 lose at 2.02 and 2.05 also for eta -> 0; exponents 12 and 14 lose at eta .002; exponent 20 breaks (T) in the limit; a direct term of .1 or .3 loses at 2.05 with exponent 30.
  So a proof must use that the claims go (almost) only to the best pairs; "claims roughly proportional to value" is not enough. Whether exponent 30 is safe or only needs a better plan is open: the defect shrinks fast with the exponent, but the search per exponent was short.
* No plan was found that beats every rule: each plan that beats a weak setting is harmless against exponent 30 or 100 without direct term.
* Not covered: more than 14 groups or 25 plays (except the feedback Maker, which made up to about 110 plays), random or adaptive Breaker rules, finite boards, rules with memory, long searches at small eta, exponents above 30 near beta = 2.

## Second program (check2.cpp, written separately from bsim.h)
Replays the main plans with its own state update and its own claim weights (usage: [TH=1] check2 plan beta eta exponent direct-term step). NUMERICAL.
* plan_pw10_202, 2.02, eta .002, exponent 10: S-1 = +35.626 (step .01), +35.627 (step .0025). Also a loss with mass weights (TH=0): +35.616.
* plan_gam_205, 2.05, eta .002, exponent 30, direct term .1: +16.681 at step .01. With mass weights (TH=0) this plan does NOT win (-.155). Without the direct term: -.153.
* plan_s0_202, exponent 30, no direct term: -.079 at eta .002, -.110 at eta .0002 (star -.0995). plan_pw10_202 against exponent 30: -.106.
