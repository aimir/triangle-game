# Log: proof or refutation of (T) for the pair rule

Labels: PROVED / NUMERICAL / HEURISTIC / OPEN. h(s) = s - s^2/2, zeta^2 = 1 - 2/beta. a, b tiny means mass -> 0.

## 0. Identity (PROVED, one line)
A play of ab by dt changes (D^2)_kb by m_a D_ka dt, so H = exp(-beta D^2) * F entrywise and F_ab changes only when ab itself is played: dF_ab = -beta (1-S_ab) exp(beta (D^2)_ab) dD_ab.

## 1. First idea against (T) (HEURISTIC, being checked)
Large set J (mass near 1), two tiny sets C, K joined to J until their pairs are used up, D = X/m_J, X near 1 - zeta. Then the tiny vertices a, b play a on C and b on K by small amounts y, e (measured as x_a, x_b).
Second order in y, e: slack = beta [ (1-exp(-th)) (y^2+e^2)/2 + y e - th y e ], th = beta m_J D^2.
With y = e this is negative when th > 1.8414. Possible only when 2(1-zeta)/(1+zeta) > 1.8414, that is beta < about 2.0034.
All earlier searches were at beta 2.02 and 2.2, where this plan has no chance.
Result 1 (NUMERICAL, stable at steps .01/.0025/.0005, own simulator with midpoint steps): **(T) IS FALSE for beta close to 2.** beta 2.0002, masses J=1-2e-4, C=K=1e-4, a=b=1e-12, plays (C+K)xJ until used up, axC, bxK with density 2 each: violation 5.368e-9 (predicted by the formula: 5.4e-9). Tiny, but real; the ratio to y^2 is what matters.
Better plan (HEURISTIC): play the star of C+K on J in many small portions one after the other. Then D_cj = 1/(beta sqrt(1-2m/beta)) at position m, and th = beta int D^2 = ln(1/zeta) is unbounded as beta -> 2. Condition th > 1.8414 becomes zeta < .1586, beta < 2.0516.
Result 2 (NUMERICAL, replayed at .01/.0025/.0005): violations of (T) at larger beta with the sequential star (plan_star8.txt: J in 8 parts, tiny C,K,a,b): beta 2.005: 7.2e-8, 2.02: 3.0e-8, 2.04: 7.2e-9 (sizes are ~ y^2, y = 2e-4). Local search (opt.cpp) at beta 2.005 found violation 4.8454e-5 (plan_viol_2005.txt), beta 2.02: 1.0965e-5.
Remark (HEURISTIC): with a, b tiny and B = 1 on C, every free claim at a or b is worth at most 1 for W_ab, so moving the free claims does not help this pair, except by closing (b, partners of a), which lowers S_ab. The first phase (star of tiny C,K on J) is also forced on Breaker by the star inequality. So (T) seems to fail for beta near 2 for EVERY rule, not only the pair rule. To be written properly.
OPEN now: how large can the violation be, and does the pair rule still win (S < 1) for every beta > 2?
Ideal computation at beta=2 with masses of C,K ignored: d(u)=1/(2u), slack rate 2x - (E2(x)-E2(2x)), violation while ln(1/x) > 2.963, total about .0027.
Files: sim.cpp (independent replay), opt.cpp (local search).
Result 3 (NUMERICAL, replay .01/.0025/.0005): beta 2.0005: violation 7.563e-5 (plan_viol_20005.txt). At beta 2.00005 the same plan has about the same violation, more than beta/2-1 = 2.5e-5, so (T) can no longer be repaired by a constant smaller than beta/2-1. But the violation sits at small S; continuing to S near 1 seems to cost more than was gained. So the consequence "S <= 1-zeta" is a separate question. Being tested: largest violation at pairs with S >= Smin.
Result 4 (NUMERICAL, search at 2.0005): no violation found at pairs with S >= .05 (best value -> 0 from below = single stars). Ratio R = slack/(beta s_a s_b), s_a = <D_a,H_b>, s_b = <D_b,H_a>, minimised over plans with min(s_a,s_b) >= sm: sm .005: R = -.72; sm .02: +.047. So the violation lives at small S only.

## 2. Accounting with final weights (sketch, HEURISTIC until written in pair.tex)
f,g = final rows of H at a,b, p,q = final rows of D, x = sum p, y = sum q. 1-<fg> = <1-f> + <1-g> - <(1-f)(1-g)>, <1-f> >= beta h(x), <1-g> >= beta h(y).
So (T) follows if <(1-f)(1-g)> <= beta[h(x)+h(y)-h(S)]. The part of the overlap closed by threats on both sides is at most beta sum p_c q_k * beta(D^2)_ck. So "beta (D^2)_ck <= 1 for all c,k" should give (T); this would hold for beta >= 8/3 since D <= 1/(beta zeta) and x <= 1-zeta.
At S = 1 (the only place where it matters for the win): needed is overlap/beta <= h(P+Q) + (1-x)(1-y), P = <p,1-g>, Q = <q,1-f>.
CORRECTION to the remark in 1: "fails for every rule" is NOT shown. If Breaker also closes C x C (cheap, C is tiny), the second order condition becomes th > 2, and th depends on how he closed C x J. Only the pair rule (closing exactly what is played) is refuted.

## 3. Statements to be written in pair.tex (derived on paper, being written)
Thm 1. (T) fails for every beta with ln(1/zeta) + zeta > 2, that is 2 < beta < 2.0516 (violation / beta y^2 -> th + exp(-th) - 2 with th = ln(1/zeta), S = 2y).
Notation: s_a = <p,g>, s_b = <q,f>, S = s_a + s_b, P = <p,1-g>, Q = <q,1-f>, x = s_a+P, y = s_b+Q; diag_a = beta int (x_a(t) - <p(t),H_k>) dx_a >= 0; E_a = closings in row a by plays not at a.
Inequality (II), all beta > 2, all pairs: (1 - W - beta h(S))/beta >= s_a s_b - Q s_b + P(1-x) + P^2/2 + (diag_a+E_a)/beta - Lam, Lam = int <D_c, H_b (f_c - f)^+> dx_b over plays of b. Same with a,b exchanged.
Proof idea: 1-<fg> = <1-f> + <f(1-g)>; <1-f> >= beta h(x)+diag_a+E_a; plays of b at c close f-weight f_c(1-<q,H_c>) - <D_c,H_b(f_c-f)>.
Thm 2. If Lam = 0 (threats of b never fall on vertices closed to a, e.g. partners of b have no other partners), (T) holds for ab for every beta > 2, a arbitrary. (If Q >= s_a then S <= y and (T) is automatic.)
Thm 3. (T) holds for all beta >= 7 (bootstrap D <= 1/(beta zeta), x <= 1-zeta).
Result 5 (NUMERICAL): scale-free search (opt.cpp OBJ 3, maximise -slack/(beta s_a s_b), min(s_a,s_b) >= .0005, up to 14 groups): beta 2.03: +.200, 2.06: -.077, 2.1: -.269, 2.2: -.48. The formula ln(1/zeta) + zeta - 2 gives +.228, -.061, -.260, -.4995. So the sequential star seems to be the exact extremal plan and (T) seems to be TRUE for beta >= 2.0516 and false below. (CONJECTURE, supported to about .02.)
Result 6 (NUMERICAL, beta 2.002): largest S at an open pair with min(s_a,s_b) >= sm: sm=.01: 1-zeta-.0908; sm=.1: 1-zeta-.297 (two untouched stars: -.103, -.305). So the consequence S <= 1-zeta survives all tests, with a single star as extremal plan, although (T) is false.
Idea for blind rules (HEURISTIC): for tiny a, b the second order slack gets the bonus <D_b, closings of a> if the free claims after a play a-k go to pairs (a,k') with k' SIMILAR to k (they hit partners of b). So spreading over similar vertices should repair the counterexample of Thm 1. Testing in blind.cpp.
Rules, first tests: an earlier version of this paragraph was WRONG in part: many "wins" in the first blind searches were step size artefacts. See section 5 for the checked version.
Next: global greedy rule. Potential Phi = sum over pairs exp((W_ab - 1 + beta h(S_ab))/eta); claims go where Phi falls fastest. It only looks at D and H, so it does not know the groups.
Result 7 (NUMERICAL): the global greedy rule (RULE=100 in blind.cpp: free claims on pair (u,v) in proportion to H_uv * V_uv^30, V = - d Phi / d H_uv, eta .001-.003; blind to groups by construction, twins are treated alike) is not beaten: largest S found 1-.2181 (beta 2.1, 775 plans, 6 groups), 1-.299 (beta 2.2, 8 groups), 1-.1539 (beta 2.05, 5 groups), i.e. the value 1-zeta of a single star (.2182, .3015, .1562) up to about eta*log. Few plans (some thousands); a much larger search is needed before believing it.
With exponent 4 instead of 30 the claims are too spread (x = .98 at beta 2.1 after a clique plus star), so greed matters.

## 4. PROVED (full proofs in pair.tex, checked by their author only)
* Thm 1: (T) false for 2 < beta < 2.0516.
* Thm 2: inequality (1) for every beta > 2; (T) fails at most by beta*min(Lambda_ab, Lambda_ba), Lambda = threats of b wasted on vertices closed to a. Corollary: no wasted threats => (T), a arbitrary.
* Thm 3: (T) for all beta > 72/11.
OPEN, missing step for "S < 1 for all beta > 2": inequality (3) in pair.tex at a pair with S_ab = 1.
Clusters by hand (2 or 4 clusters, a and b playing them in turn, then everything; beta 2.02): no win, neither against the pair rule (S <= .71) nor the greedy rule (S <= .78).

Thm "symmetric form" added to pair.tex (PROVED): 1 - W - beta h(S) >= beta (s_a s_b - s_a P - s_b Q) - <c,c'>, c,c' = closings by threats at a and b.
NUMERICAL (opt.cpp OBJ 7): the right side of (1), better order, divided by beta s_a s_b, minimised over about 5*10^5 plans: beta 2.01, S>=.5, s>=.01: .80; beta 2.002, S>=.8, s>=.002: .76; beta 2.0005, S>=.5, s>=.002: .75; beta 2.05, S>=.3, s>=.01: .73. So (3) should be true with much room and (1) is strong enough for the win.

## 5. Rules that do not know the groups (NUMERICAL, checked version)
Model: free claims after a play a-b go to (a,k') with k' ~ b or to (a',b) with a' ~ a (row with the larger star deficit first). Twins are treated alike.
Plan plan_bip.txt: tiny sets A,B (mass .003), play A x B to density q, then A with everything. Value = largest S - 1 (steps .01, .0025, .0005 agree to 3 digits, shown for q = 30..200):
* uniform over all k': LOST at 2.05 and 2.1 (S > 1 for q = 30, 60); at 2.2 S = .80.
* two-step walk (D^2 + .1 or + .02): LOST at 2.05 (all q); with + .1 also at 2.1. Normalised walk (power 1): LOST at 2.05, 2.1.
* similarity exp(-|D_k-D_k'|^2/tau^2): tau .3 LOST at 2.05, not at 2.1; tau .05 not beaten (S-1 = -.150 at 2.05, -.213 at 2.1; star: -.156, -.218).
* pair rule and greedy rule: not beaten, S-1 = -(zeta) up to the lag of the rule.
Reason: an edge inside A x B creates a need of beta claims at each of its two ends (minus threats). A claim (a,k') with k' outside B serves one needy end only. If claims are spread, both A and B fall behind the star inequality (deficit .12 seen), and a star of a in A cashes in. Claims must have two needy ends: k' really similar to b, or a rule that looks for such pairs.
* Greedy rule (potential over all pairs, see Result 7), after repairing the integrator: some 10^4 plans, up to 9 groups, beta 2.02, 2.05, 2.1, 2.2: no win; best S-1: -.094, -.154, -.216, -.299 (star: -.0995, -.156, -.218, -.3015). Clusters by hand: no win. This rule never uses the partition, so splitting by Maker costs it nothing beyond what the search can do.
* Conclusion: for a finite number of groups the knowledge of the groups is not the real obstacle; rows of D show the groups as soon as they have been used. The greedy rule is the candidate for the board. A proof would need the loss bound (3) for that rule. OPEN.
Files: blind.cpp (RULE 0 pair, 1 uniform, 2 similarity, 3 walk, 4 normalised walk, 100 greedy; TAU, ETA, MMIN, HH by environment).

## 6. (T) with an error term (NUMERICAL, replay .01/.0025/.0005)
plan_viol_20005.txt: violation 7.833e-5 at beta 2.0001 (beta/2-1 = 5e-5) and 7.867e-5 at beta 2.00005 (beta/2-1 = 2.5e-5). So the form (T) + delta with delta < beta/2-1 also fails for the pair rule when beta <= 2.0001. What survives all tests is only S <= 1-zeta. A usable target is (T) for pairs with S >= 1/2 (or any fixed s0 < 1), which is enough for the win because S grows continuously.
