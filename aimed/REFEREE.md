# Referee report on aimed.tex

Status: in progress. Legend: OK / OK after a small repair / GAP / not verified.

## First pass (derivations redone; hostile second pass below)

Section 1 (definition of G_beta)
- Load, mu, K, rho, translation to 1/q: OK. mu = m_i m_j h = l/n; with h = n/q one gets beta*K_uv = number of common neighbours.
- Remark (5): alpha_x <= C n mu = C l: OK.

Section 2
- Cor. fixed: OK (the factor of x at y is F*(th+,y)/F*(th,y); the second factor uses the new feature of x, so F = F*(th_x,th_y) is exact).
- Remark on the model R of [F]: OK after a trivial repair. The cost there is computed with both ends moved separately from the old state, here one after the other. For the played pair itself, without the left inequality in (mix), the second fall can be larger by O(K^2C^2 l^2/n^2) = O(l) mu. So containment holds for every larger beta, not for the same beta.
- Prop. four (beta > 4): OK. Re-derived: alpha = (c/zeta) l, Sum m alpha = C mu; F_ij >= xi_0 forces a_i,a_j >= xi_0; M_i <= (1-a_i)/c + theta; S <= (a+b-2ab)/c + 2 theta; cost <= c(a_i+a_j) mu; bilinear corner values 0, c+beta/c, 2c. Works also for steps with load up to 1/2.
- Cor. static: OK as an implication. Re-derived: C_a = 2(1+L'M)^(a-1) from the recursion; Sum m|dtheta| <= 4(1+L'M)^d mu; scale condition 80/300 <= 1; error term K_1 C h_0 <= kappa^2/4 against the needed kappa^2/(1+kappa). Small repair of wording: theta_i(D) must be divided by L' = 3L (the L of the definition), not by L.
- The corollary is not empty: with one feature (the level) and F* = N(x)N(x'), N = 1-cx with an exponential end, the condition reads 2c + beta/c <= beta, so (M)_beta holds for beta > 8.
- **FALSE STATEMENT (not used in the main theorem).** Section 2: "So the question whether sqrt 2 is the right constant is reduced to one inequality (static)", and Section 6, limit (3): "whether (M)_beta holds for beta near 2 is open". (M)_beta fails for every beta < 1 + sqrt(17)/4 = 2.0307..., by the theorem in memoryless/NOTES.md. I re-derived that theorem and checked that it applies to (M)_beta: F_ij(D) = F*(theta_i(D),theta_j(D)) is symmetric under renaming, does not increase in any density, and (static) gives cost <= beta(1-S). Masses go to 0 for fixed F*, so partners of a star keep the feature of a fresh cell. The only new error is the threshold: Maker may use pairs with F >= xi_0 only; but xi_0 <= 1/(100 L), and (M) is demanded for every L, so this error can be made smaller than the margin.
  Chain: star at a alone: 1-bx+bx^2/2 <= w_a <= (b/2)(1-x)^2 + O(xi_0) (b = beta). Set T of mass t, all pairs inside T played to density y < 1/b, G and g = closed share in TxT and Tx(rest). Monotony: g >= (b/2)t y^2 - (b-2)/(2(1-t)). Row bound: tG+(1-t)g >= b t y - (b/2)t^2y^2 - (b-2)/2. Budget: tG+2(1-t)g <= b t y. Together (b/2) t y^2 (1-2t) <= b-2; t = 1/4, y -> 1/b gives 1/(16b) <= b-2.
  So Cor. static can give at best sqrt(2.0307) = 1.4251. This says nothing against G_beta itself, whose rules may use the history.

## Section 3 (model L+)
- Definitions consistent; G_xy > chi iff at some moment both gains were > chi (gains do not fall inside a window): OK. The end of window r counts, also as a later value: OK.
- Remark on rules of L^c: OK (S, playable pairs and Maker's rights are all smaller; parameters of L^c for 4L give L C^2 delta <= chi^2 with C = 2).

## Section 4 (Prop. sim)
- 0 Constants: OK. No circle: data for 2L -> eps -> L,D -> tau -> varsigma,B -> vartheta -> chi -> delta -> n. nu <= 2/5, xi_1 <= 1/5. Nothing depends on n.
- 1 Side game: OK. b-hat = b; alpha_x <= C/q; one common neighbour gives beta_0*K-hat = beta_0(1+kappa)^2/beta < 1, so the pair may still be open in G; this is the harmless direction.
- 2 (lab): OK. The oldest waiting order was given at most delta ago, so all steps since then lie in the present window or the one before.
- 3 Claims, debts: OK. J v_0 <= f, number <= B, total at x <= 2LA m_x. No claim is stored: T_x(l) are late demands and are paid from the present budget.
- (pend): OK, given (debt).
- 4(a): OK. Steps with g_y <= 2chi give 2chi A; in the others g_x < 2chi and all but the last of a window are inside g_x: (2chi + C/q)*2A.
- 4(b): OK. Sum mu <= L/2, Sum mu g_x <= (delta+mu)*2A; the total is <= 4KCAL eps, plus 2(D+1)varpi.
- 5: OK. 4 e^{-1-1/8} = 1.298 > 1; 1/(1+kappa/2) bound OK; 1-b_i-b_j >= kappa/3.
- 6: OK, including the accounts: P-hat <= P because w > tau_0 forces w' > tau; C-hat >= C - zeta because Sum |dr_xy| <= 1 for each pair.
- 7: OK. Q <= f - 2 eta mu; J v_0 >= Q + eta mu; in the case M >= 2beta/(tau q) every claim has full size v_0; growth of Phi by orders <= e^{D/tau}; own label changes do not enter w'_y.
- 8 Induction: OK.

## Section 5 (Prop. real)
- Constants, translation to the board: OK. n^2 f = (1-b)q; delay (Dn+1)P/(nq) = O(n^{-1/8}); number W of windows bounded by C_0/(2 delta)+2.
- Paid threats, (bp): OK, uses Lemma 8 for w in T_v (gamma = 1) and U_v inside G_v at the start of a turn (rho = 1).
- (f1), (f2): OK. l^1-Lipschitz with constant 1/chi; future windows have a = 0 and change nothing.
- Lemma 7 (jars): OK. Growth factor (2k/20)(81/80) = 2.025 k/20 against losses 2.97 k/20 (jar emptied) and 2.91 k/20 (actions), k = kappa. A jar that first loses units and is emptied later in the same turn is covered, because its term is compared with the value after filling. Jars store demands, not claims.
- Lemma 8 (no open pair with G > chi): OK. 12 C^2 delta <= 12 chi^2/L <= (12/25) kappa beta chi^2. "Gain now" in step 5 of turn j must be read with the window of turn j; with this reading the partners y have activity >= chi/2 in windows r-2, r-1, r.
- Lemma 9 (S1): OK. [L3] Lemma 8 re-derived (more than (5/2) tau n marked pairs claimed at one end against 2 tau n). Lemma 5(c) for the threshold xi_1: the proof is the same. Worn out pairs: 25 xi_1 n against 2 xi_1 n.
- Lemma 10 (turn): OK. Sum of claims (1 + kappa/6 + 8 kappa) q + O(1) + 2k_n < (1+10 kappa) q. The random claims never hit a claimed pair (y is uniform among the open ones); |U_x(R)| <= N is what pays for closed pairs. [Cr] Lemma 3 re-derived with the new steps: only |U_x| falls further, by O(q); accounts of special and normal vertices unchanged.
- Lemma 11 (few special vertices): OK. [Cr] Lemma 5 re-derived. Union bound: exp(3 C_0 sqrt(beta) n^{3/2} ln n) families against exp(-(K_X/4) eps_0^2 n^{3/2} ln n). The random part of the history is in the records of all n vertices (e^{O(n ln n)}). Activities are not needed there.
- Lemma 12 (few exceptional partners): OK. Rounding loses eps q/8, sigma loses eps q/4, so eps q/2 is left. Families e^{K_1 (q+k) ln n} against e^{-k eps^2 q/(2C_0)} with k >= K ln^2 n. The number of level sets R is constant. The E_i are disjoint. The checkpoints t_i, the level sets and sigma are fixed in each member of the union, so an adaptive Maker is allowed.
- Lemma 13 (noexc): OK.
  - (own): OK after a trivial repair: sigma = min(1, rounded phi). Probability e^{-eps^2 q/(512 C_0)}, n^{O(1)} choices (t is covered by the "at some t >= s" of [L3] Lemma 5(b)). A° is determined by the past of s.
  - Growth: OK. eps (1 + 3/16) q + 2z + o(q); label changes T/P = O(n^{1/8} ln^2 n); claims at w cost Tq/(tau n) = O(ln^2 n). f*phi may depend on the future, this is harmless because "not exceptional" is a statement for all f at once.
  - No open pair reaches 2 eps: OK. t - s <= T in both cases; z <= TC/(chi q) = O(ln^2 n).
- Lemma 14 (row bound): OK. [Cr] Lemma 9 re-derived: duties belong to part (C); b_x counts them, max b_x = O(q), Sum b_x = O(q), so Sum Delta^2 = O(q^2) = O(n). Before step 6 the row x* lost only O(q) pairs.
- End: OK.

## Cited probability lemmas (proofs re-derived)
- [L3] Lemma 4 (weights): OK. [L3] Lemma 5(b),(c): OK. [Cr] Lemma 4 (each pair has its own time): OK. They need only: decisions other than the random ends are determined by the past, theta <= 1/|U_x(R)|, and times/numbers fixed in the union bound. This remains true here.

## Second pass: the places named as dangerous
- Saved claims: none. Debts, jars, the queue and the lists of marked pairs are demands; every claim is paid in its own turn.
- Empty rows: a row claim with no open partner makes no claim and changes no open pair. A jar without a legal pair is emptied, and Lemmas 8 and 9 use exactly that this does not happen while the bad pair is open.
- Small open masses: exponents are bounded by s n/tau; |U_x(R)| < N only makes the board better than the model.
- Late labels: the error is bounded for every single counted pair, not on average; pairs with G >= 2 chi have no bound but are not counted in S, and in the open mass only their average (4(b)) is used.

## The hypothesis G_beta
- Not empty for beta > 4 (Prop. 4 correct).
- Scale condition near beta = 2: I found no obstruction. Test with the critical case, one star: w = (1-x)^2 needs alpha = 2l/(1-x), so with the bound C the rule works up to 1-x = 2/C, where F = 4/C^2. This is below xi_0 = 1/(10 L C) as soon as C >= 40 L. So C large and xi_0 = 1/(10 L C) are compatible with it. For general plays the question stays open.
- Stronger than needed (weakens the theorem, does not break it): (i) the rule must win for all loads l <= h_0, but only l = (1+kappa)/sqrt(beta n) is used; (ii) in G a pair may be played again and again, on the board only once. Both may be dropped from the definition.
- Stronger than it looks: S_ij counts F_kj also for pairs kj with rho_kj = 0 or r_kj = 0. So forced claims help Breaker in the budget only, not in the winning condition. Models in which forced claims count as closed pairs in S are easier for Breaker, and a rule that wins there is not a rule for G.
- Whether G_beta can be won for some beta near 2: not decided here.

## Numerical checks
Very small runs only: random and greedy sequences for the bound 4(a) (largest value 0.23 of the bound), three demand patterns for the jars (contents stay below 2). They could show a gross error only.

## Verdict
Theorem 1 is proved, as a conditional theorem; no gap in the chain. Repairs needed: wording only. The false remark on (M)_beta near 2 must be corrected (Section 2 after Cor. 3, Section 6, limit (3)).
