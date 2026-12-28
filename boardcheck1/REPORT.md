# Referee report on board.tex, Sections 1 to 7

Written by an AI agent; not checked by a person.
Labels: CORRECT / WRONG / GAP (repairable, with repair) / UNCLEAR.
The other notes in the folder of board.tex were not read. (H_beta) is a hypothesis here and was not examined.

**Result.** I looked for an error and found none that matters. Every lemma of Sections 1 to 7 could be re-derived with its constants. Two places need a clearer sentence (W1, W2 at the end). This is one reading by hand plus small simulations; it is not a proof check by a second person or a machine.

| item | verdict |
|---|---|
| Section 1, constants, S_t, f_t, g_t | CORRECT |
| Theorem cal (calibration) | CORRECT |
| classes (B), (R), total weight of all tests | CORRECT |
| Section 3, strategy, number of claims, clocks, strip bound | CORRECT (wording W1) |
| Lemma sets | CORRECT |
| Lemma load | CORRECT (wording W1) |
| Lemma fast | CORRECT |
| Lemma rep | CORRECT |
| Lemma bulk, (equi), (Srep) | CORRECT |
| Lemma flag | CORRECT (wording W2) |
| Lemma last | CORRECT |
| uses of these lemmas in Sections 8 to 11 | match the statements |

## Section 1
(1+rho)q <= hat q. The new threats after e_t = ab are exactly q S_t(a,b) different pairs; each contains exactly one end of e_t, so it is closed "by a play at" exactly one vertex (this gives E+A+B <= P later). f_t is a whole number > eta q/2, g_t = 1/(beta_n(1-S)) < 2/(eta beta_n) <= C_0. T_0 = 2/(eta beta'), Lambda = 5/(eta beta') and T_1 leave room for beta_n -> beta'.

## Theorem cal
1. m_t is the minimum over the pairs open BEFORE the turn, threats included. So v >= m_t, G_t(e_t) >= m_t, sum kappa lambda Delta <= f_t(v-m_t) <= q(v-m_t). Right.
2. Pairs open after the turn were open when the free claims were chosen, so G_t >= v on them. Claims made after the free claims only remove pairs. So m_{t+1} >= v - delta, and delta is taken over the same set of pairs as in V_F. Right.
3. |u| <= 2 kappa a + 2c rho <= 8c <= 1/5; e^u <= 1+u+u^2; |e^u-1| <= 1.2|u| (0.2214 <= 0.24); e^u <= 1.3; u^2 <= 8 kappa^2a^2 + 8c^2rho^2 <= 16c kappa a + 16c^2rho, with a <= 2q, rho <= 2. Right.
4. q delta <= sum lambda(2.4c kappa a + (2.4c+1.3)c rho), as q kappa = c. Right.
5. 16+2.4 < 23 and 18.4c - 0.7 <= 0.46 - 0.7 < 0. Right.
6. Phi_t - q m_t does not grow, G_0 = 0, m_t <= max G_t <= kappa Phi_t, so Phi_t <= 1/(1-c) <= 2. Right.
7. Turn of another class: v = m_t, a = 0, only V moves. Right.
8. F_{t+1} is known before turn t+1, so V_F up to turn t is known when lambda is needed. Maker may choose e_t after seeing G_t. Right.
9. Sum over j classes: j^2 q ln(2/w) + (23/j)A + 2jqV. For (C2): g_t f_t = n/q and |g_t - gbar| <= C_0/j give 24. Right.
10. The last turn of the game (fewer than f_t open pairs) is not covered by the computation. It costs at most 2q and nothing after it is used; in the situation of Section 8 the game is not over at t*. Harmless.

Simulation (classes, tests that move, other claims, four kinds of Maker, 40 pairs of tests, up to 5000 turns): Phi_t <= 1 + q m_t held at every step up to 1e-16, and |Z_F| stayed below its bound (at most 8 percent of it).

## (B), (R), and all tests together
A_F <= 2 sum f_t <= n^2. (B): j^2 q C n ln n + 24n^2/j + C j n^2/ln^2 n = O(n^2/j). (R): j^2 q ln^3 n + 2jq n^0.42 = o(n).
Kinds of tests and ln(number): one vertex (ln n); pairs of sets X,Y with own weights (1/4)n^{-|X|-|Y|-3}, sum <= n^{-3}e^2/4; Lemma rep (Cn ln n); Lemma bulk, free and threats (Cn); Lemma last, F^1 to F^4 for all checkpoints, x, y, z, p, cells: (r_n+C)ln n + r_n ln r_n <= 2 ln^2 n + ... <= ln^3 n. Give each kind a fixed share of the total weight; this changes ln(1/w) by O(1). The weights of the bulk tests do not depend on r_n, delta_n, xi_n. Right.

## Section 3
Claims in (3)-(5): 6/20 + 1/8 = 0.425 of rho q plus 7 roundings. Step (6): 2 Gamma/ln^3 n = rho q/8. Together with exactly q for threats and free claims this is at most (1+rho)q. For t < t* every open pair has S_t < 1 - eta/2, so f_t > 0 and all threats are answered; no open threat exists at the start of a turn, so Maker cannot complete a triangle. Breaker can compute everything he needs (S, loads, flags: all data at time s; tau_y is only used through min(tau_y, s/nq)). Clocks: growth per turn at most 1/(nq)+1/q+3q/n. Strip bound: right, the closings of the last turn are the only ones not counted. W1 below.

## Lemma sets
(a) Turns <= (n^2/2)/(eta q/2) = nq/(eta beta_n). due <= n + (24/j)(n+due) + o(n), so due <= 1.1n, |N| <= 2.2q/(eta beta_n) <= Lambda q, A_F <= 2.1n. Right.
(b) Factors: free claims give at most |X||Y|/2, the left side is at least (eta q/4)e(X,Y), so e <= (2+o(1))|X||Y|/(eta q) + (8j^2/eta)(|X|+|Y|+4)ln n. Right. It also holds in the middle of a turn after step (2), which is what step (6) needs.

## Lemma load
Cost of a service: Theta|K| <= (15/eta)|K| + (|K|+|P|)ln^2 n, so |K| <= 2|P|/ln^3 n. Uses load <= 3q, true for a turn if (a) held in the turn before. Right, also for a vertex with about q closings in one turn.
Closings at one x in one step (6): 6q/ln^3 n from its own service plus Gamma/ell from the others. Right.
Backward induction, checked line by line: input per turn <= 2(1+q+rho q/2)+2 rho q/8 <= 5q. The vertex of X_i with the largest load after turn t-i was not served, so every served vertex had at least this load (ties do not matter), and the services stopped with a sum >= Gamma-3q. Served vertices of X_i have load 0 afterwards, so M_i is a sum over X_i without B, and adding B gives >= alpha_i|X_{i+1}| and >= M_i + Gamma/2. If few vertices have load >= ell, the bound Gamma is not reached and the vertex would have been served: covered. The harmonic sum is 640 ell(1+2 ln n)/(rho ln^3 n) <= ell/2. At i = t+1 the load is 0, contradiction. Right.
(b) x not served: 1 + 2 ell + q/ln^2 n. x served: 1 + Theta + q/ln^2 n, because the set P(x) of the service contains all closings of steps (0)-(5) of this turn, and N_{t+1}(k) is used. The growth of N(k) in the same turn is the 1. Right.
(c) O^u changes only in a service (then it loses exactly P(x)); the sets P(x) are disjoint and have >= ell elements. Right. Pairs closed in step (6) stay in O^u as part of the next load.
Simulation of the rule with three adversaries (all vertices raised to ell-1 first; raising the unserved ones; bursts of q on one vertex): the largest load after the service was below ell for Gamma as in the lemma and below 1.4 ell for a much smaller Gamma.

## Lemma fast
At most 4 delta_n n/sigma_n + o vertices reach sigma_n, so at most that many pairs at a vertex become w-fast; pairs claimed in different full plays are different; E <= C delta_n^{2/3} q. The map "play xk -> last play at x before it" is injective, so the first case gives at most E plays. In the second case k is played at least theta_n q - 2 times in [u,t) and all these plays are full at k. Right. Both ends and both windows are paid for in step (3) (4 rounds per turn). The window [s^0, t*) of Section 7 lies in one window [s_w, s_{w+2}). Simulation with three orders of play and the worst choice of the claimed pairs: far below the bound.

## Lemma rep
The parameters (signs, t_k, t'_k for every k, the set Y, the three times for every y) are constants of the test; for every value the test is determined in advance, and the family contains all n^{Cn} values, so using the values that turn out to be right is legitimate. The maximum over (t,t') is taken for each k separately, because t_k, t'_k are parameters for each k. V_F <= n. The two halves of the test give each ordered pair (k,y) once with weight 1/2. Error C/j. Right. The layer formula gives all weights psi with the same eps_n.

## Lemma bulk, (equi), (Srep)
(equi): one factor C_0 for D and one for H, 3q pairs per one-sided limit. Right. (Srep) is Lemma rep with y in the role of x; at most 6q partners change. Right.
Free claims: F and F' = F(1-S_t); on pairs that stay open S_t moves by <= 6/ln^2 n per turn (Lemma load(b)), in total 6T_0 nq/ln^2 n; the indicators cost 4n+1. Error of the second step: q*(q/n)*C_0 err = O(err). Right.
Threats: normalisation 2 Lambda q and the two orders of {x,k} give each pair (x,y) closed by a play at x once. Movement: indicators 2n+1, closings 3/(Lambda ln^2 n) per turn, changes of Y_{I'} in total 2n/(Lambda q). Error after multiplication with 2 Lambda q * q/n: 2 Lambda beta_n C_0 err = o(n^2). Replacement by D-tilde: n*(q/n)*C_0*q*eps_n n = C eps_n n^2. The factor beta_n/n^2 = q^2/n^3 is right. Delta^B is the same with the roles exchanged. Right.
There is no diagonal term (N(k) does not contain k, D-tilde(k,k) = 0). The bound is uniform in u, psi, s and in cells of length >= 1/ln n; it depends only on j and the constants, not on the slow sequences.

## Lemma flag
Number of flagged vertices: one term for the first quantity (Lemma rep, summed over y) and 3 r_n^{r_n}(T_1r_n+2)^2 terms for the balances. The bound is eps_n times a function of r_n, so r_n can be chosen after eps_n. No circle: eps_n comes from j, n and Lemma load(b), and none of these depends on r_n, delta_n, xi_n. Killing takes 0.4 (beta'/beta_n) delta_n nq + 1 turns, less than a window. A play of Maker at a flagged row only closes pairs there. If t* lies in (s_w, s_{w+1}], the flags at s_{w-1} are used, and these rows were empty at s_w < t*: right. At s_0 nobody is flagged: right.

## Lemma last
Range of the tests: S^fr <= 2 Lambda, so |F^3| <= 1; |F^4| <= 1. All data are known before the turn (frozen data and psi at s^0; O^u_t(x), N_t(x), c_x(t) at time t). Movement: 4 changes of indicators; N_t(x) costs at most Lambda in total; services cost Theta/q each, n/ell times, together C n^0.4 ln^5 n. Lemma load(c) applies because N_{s^0}(k) is a subset of N_{t+1}(k). err_F <= 72n/j + o(n), uniform over x, y, z, p, I and s^0.
(a) right. (b) S_t <= S^fr + (plays at k since s^0)/q; the loss is q(2 theta_n Lambda q + 3 sigma_n q Lambda) = C(theta_n+sigma_n)n; directions of all inequalities right (O_{s^0}(k) and O^u are larger sets, so S^fr is an upper bound). (c) lower bound by N_{s^0}(k); exchange of O_t(x) and O^u_t(x) costs 2 Lambda q^2/ln^2 n = o(n); then Lemma rep with t = s^0, t' = T for the single vertex x (allowed: that lemma holds for every x). Right.
r_n eps'_n <= C(r_n eps_n + r_n/ln ln n + 1/r_n + r_n^{-5/3}) -> 0 if r_n is slow enough.

## Uses in Sections 8 to 11 (read once)
- Lemma eqbulk uses Lemma bulk with fixed r, s = t*, and psi, u that are averages of fixed functions: covered by "for all u, psi".
- (Srep) is used two-sided for typical pairs and, in Lemma Sup, for the centre x* and the average over y: covered, since (Srep) holds for every centre.
- Lemma Sup: for t <= s^0 the first flag quantity (maximum over t <= s) is what is needed; for t >= s^0 Lemma last(a), one-sided; the exchange of O_{s^0}(y) and O_t(y) costs C_0 omega_y, small on average over y; every y is closed at most once, so the average over y is the right measure in Lemma last(b).
- Lemma eqmark: before s^0 the errors are r_n^2 xi_n = 1/r_n and r_n xi_n; after s^0 r_n eps'_n. (psi) is a z-average with weights in [0,1], which the flags bound because they contain the average of the negative parts. All needed inequalities have the right direction.
- Closings by plays at y in the last window are dropped for x* (B part). This is allowed because the subtracted term grows by at most C times the average of omega_y.
- Section 11: step (4) gives at least eta rho q^2/160 different y; S_t(x*,y) differs from the value at step (4) by at most 1/q. Right.
- I also followed Section 10 once (constants C_1, C_2, C_3, the gain beta theta(theta-1), sampling). I found no error, but this was not my part.

## Attempts to break a lemma
- Star at one vertex; many hot partners k played just before xk (stopped by step (3)); partners k from a set of about sqrt n atypical vertices, about which Lemma rep says nothing: the tests F^3, F^4 move their S and their threats to the free claims at x, which are about n many and therefore typical on average. No violation.
- A burst of q closings at one vertex, and slow filling of all loads: Lemma load holds.
- Rows spoiled just before t*: two windows are enough.
- A last play on the only open pair of a region: the deficit is at most q per class and test, inside err_F.

## Wording
- W1 (step (6)): "as long as the sum is at most Gamma" must mean: he stops at the first vertex that does not fit. If he skipped it and went on with smaller loads, the step "each served load is at least the maximum over X_i" in Lemma load would not follow.
- W2 (Lemma flag / Lemma last): r_n has to satisfy the conditions of BOTH lemmas and is fixed before the strategy. Lemma flag chooses it, Lemma last adds a condition afterwards. There is no circle, but it should be said once in one place.
- Tests are used only for t < t*; put F_t = 0 for later turns, so that the values stay in [-1,1] for every history.

## Not checked
(H_beta) and its proof; Sections 8 to 10 only in one reading; the cited standard theorems; no explicit bound for n.
