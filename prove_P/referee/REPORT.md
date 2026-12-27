# Referee report on `D_proof.tex` (fluid pure-local Breaker, beta >= 2)

**Verdict: correct with minor fixes.** Every displayed inequality was re-derived by hand, including the diagonal case, and holds.
One step (S <= 1 at the plays before the first tie) is quoted from a paragraph that already assumes it. A two-line induction repairs it.
No counterexample was found numerically. The report covers the fluid model as defined in the document, not the step to the real game.

## Issues

1. **Sec. 5, "(D*) persists", "S <= 1 at all plays before T by the first part". Minor gap, repairable.**
   The first part uses (1) for type j and the free-closure bound of (2), and both assume S <= 1 at all earlier plays. As written this is circular.
   Repair: let T be the supremum of the times up to which (D*) holds for all types *and* S <= 1 at every play.
   At T both hold for the past, so the first part gives S_ij(T) < 1 for each of the finitely many open pairs (<= sqrt(2/beta) < 1 if beta > 2, strict by Prop. 3 if beta = 2).
   By continuity S <= 1 persists for a short time, and the existing argument then extends (D*). The heading of the first part should say "and S <= 1 at all earlier plays".
2. **Lemma 2, (1), second inequality. Cosmetic.** Passing from beta(1-T_i(j)) to 2(1-T_i(j)) needs T_i(j) <= 1. This follows from T_i(j) <= S_ij <= 1 at the play, but is not said.
   x_i <= 1 should come from the first inequality: at x_i = 1 it gives U_i = 0, so type i cannot play again.
3. **Lemma 2, (1), diagonal terms. Cosmetic.** The forced closure of W_ii has rate 2 m_j delta_ij (only m_j delta_ij is needed), that of W_ij has the extra term m_i delta_ii, and for i = j the rate for W_ii is 2 m_i delta_ii. All are in the right direction. One sentence would help.
4. **Persistence, first play of a type. Cosmetic.** If x_i(T) = 0 the compact set is empty and only the case a_1 = 0 <= v_0/2 occurs. It works, but is not mentioned.
5. **Case III, first sub-case of B > 0. Cosmetic.** The bound silently uses A_1 <= sqrt(2 tau).
6. **Remark 1. Slight overstatement.** Prop. 3 uses (D*) only for type i, but it also assumes S <= 1 at *all* plays, which needs (D*) for one endpoint of every played pair.
7. **Remark 3. Cosmetic.** The margin (beta-2)/4 is first order, for beta near 2 only.

## Points checked by hand

- Bookkeeping: beta appears as beta v dt / m_k in the free closure; T_i(j) is the integral of 1-C_ts over s < t with C at time t; W at time max(s,t) is at most W at time t for s > t, so the row bound over all of [0,x] is legitimate.
  A pair stops being played when W_ij = 0 and stays 0.
- Every use of (D*) in Prop. 3 is for type i at time T, with a weight in [0,1] on all of [0,x]: 1-C_t. and e+f(1-C_t.). The partner enters only through (1), which needs S <= 1 but not (D*).
- Step 1, both bounds of Step 2, (A), (B), (Cc), and the contradiction z >= s(y) > z.
- Static lemma: cases b <= a/4, 1/2 <= c < 1, 0 < c < 1/2 are exhaustive; replacing w by z in Case II is legitimate; b = 0, h = 0, kappa near 0 or 1, c near 0, 1/2 and 1 are covered.
- Persistence: both endpoints, untouched types, weak-* compactness, both ranges of a_1.

## Computations (all code written for this report; the author's scripts were neither run nor read)

| file | what | result |
|---|---|---|
| `exact_checks.py` | all constants and algebraic identities of Sec. 4, rational arithmetic only | all pass; 6/5-(4/5)t0(8/25) = 1.001703; table (E) 1.04508, 1.07494, 1.06449; bracket at 1/2 = 0.325; B-bounds 0.1077, 0.2164, 0.1945 |
| `case3_grid.py` | E > 0 by subdivision in float interval arithmetic (padding 1e-13) for c in [1e-4, 1/2], all u; grid check of the chain down to c = 1e-9; 4e6 random points of (III) | proved on the boxes; min E/d = 0.00579 (d = sqrt(2c)), at c = 1/2, u = 0; (III) min 0.78208 against 0.77460 |
| `static_search.py`, `static_smallb.py` | random and optimised data for the static lemma, 1 to 5 atoms, also with c fixed; two-level grid down to c = 1e-6 | min s(y)/z = 1.234806 at a = kappa = 4/9, b = 1/9, as the document says. The fixed-c optimiser found no feasible start at c = 0.02 and 0.005; the grid covers that range |
| `tie_steps.py` | Steps 1-3 at an exact tie, 300000 random block data (119170 with b > a/4) | no violation beyond rounding |
| `facts.py` | (1)-(4), and Steps 1-3 rescaled by the actual minimal ratio, on random schedules (numpy simulator) | 7368 schedules, 31007 (schedule, type) pairs, no violation |
| `sim.cpp` | exact model, RK4; (D*) with threshold sets, S on open pairs; random schedules and hill climbing | see below |

Simulator: 213745 random schedules (up to 16 types, beta in {2, 2.05, 2.3, 3, 6}): min 2 int ev / (int e)^2 = 1.2185, max S/sqrt(2/beta) = 0.8855.
Hill climbing (6 runs with the final code, masses >= 1e-3): (ratio-1)/(1-x) never below 2.09; largest S/sqrt(2/beta) = 0.9600. Finished stars approach equality, as Prop. 3 predicts.

An earlier version of the climber reported ratios of -3e9 and S = 45. These came from explicit RK4 being unstable at coarse steps when both types are tiny:
the same schedules gave ratio 1.0066 and S/bound 0.9965 at a 20 times smaller step, and the events vanished once the step was limited by the closure rates. They are not counterexamples.
All counts and extremes above are from runs made after that fix.

## Not checked

- The fluid-to-real-game step, and `REDUCTION.md`, `P_false.tex`, `fluid_claim.tex` (not read).
- No formal proof assistant. The E > 0 subdivision uses padded floating point, not directed rounding; the hand proof does not depend on it.
- Numerics cover finite samples of schedules; hill climbing is local.
