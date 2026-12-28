# Two ideas towards sqrt 2 (working notes; nothing here is a finished proof)

Notation of pair.tex. p, q = rows D_a, D_b; f, g = rows H_a, H_b; P = <p,1-g>, Q = <q,1-f>, s_a = x_a - P, s_b = x_b - Q.

## A. S < 1 for the pair rule, for every beta > 2
Goal: no pair can reach S = 1 (first time). So s_a + s_b = 1.
1. DERIVED (short algebra, uses Lemma "star inequality"): x_a = 1 - s_b + P <= 1 - zeta, so P < s_b, and in the same way Q < s_a. Since 1 - W = <1-f> + <f,1-g> <= 1 and <1-f> = beta h(x_a) + e_a, a contradiction follows from
   <f,1-g> + e_a > (beta/2)(s_b - P)^2 + 1 - beta/2.   (A)
   That is inequality (3) of pair.tex in another form. The right side is quadratic in s_b, the left side is a number of closings, linear in s_b.
2. Pure case, P = Q = 0, forced overlaps only. With u = beta D^2 (row a), v = beta D^2 (row b): <u> <= beta x_a, <v> <= beta x_b, and the overlap is at most <(1-e^{-u})(1-e^{-v})>. Needed: at most beta x_a x_b when x_a + x_b = 1. NUMERICAL (linear program for the concave envelope on a grid, beta = 2): ratio .81 at x_b = 1/2, .85 at .2, .93 at .05, .978 at .01, .997 at .001. So the pure case is fine, and tight only for x_b -> 0.
3. Free closings of a (partners j of a with p_j > 0) in the overlap: if threats of b hit them, P grows: P >= <p, 1-e^{-v}>. And c with theta_ac = beta <D_a,D_c> has f_c <= e^{-theta_ac}. So s_b counts the plays of b with weight f_c <= e^{-theta}, while P grows at a rate of about theta. P < s_b then forces theta e^theta <= 1, theta <= .57.
4. For s_b -> 0 inequality (A) can only fail if b plays stars c of level 1 - O(s_b), almost all of whose partners are closed to a, while a is itself a star of level 1 - O(s_b). NUMERICAL and by rearrangement (free closings only): two complete stars have theta >= pi/2 (opposite orders). This contradicts point 3. HEURISTIC for stars that use threats.
5. Induction: up to the first time S = 1 - zeta' every free claim rate is >= beta zeta'. This settles s_b <= sqrt(zeta^2 - zeta'^2) at once (DERIVED, not checked twice).
Missing: one inequality that covers all s_b in (0,1), P, Q > 0, plays of b with small f_c before plays with large f_c, stars with threats.

## B. A rule for the real board without groups
For a potential Phi = sum over pairs ab of phi_ab(|O(a) cap O(b)|, S_ab, ...) let V_uv >= 0 be the fall of Phi when the open pair uv is claimed. Greedy rule: answer all threats, then claim the open pairs with the largest V.
1. Greedy lemma. PROVED in greedy/greedy.tex, Theorem 2: if Maker's gain at ij is at most (1 - eps)(q - S_ij) times a benchmark A <= max V, and A grows by at most a small factor per turn, the greedy rule keeps Phi bounded, also when fewer than q open pairs have V >= V_ij. CORRECTION: an earlier version of this point said that rows change only by a factor 1 + O(kappa/q), so that no growth condition is needed. That is FALSE for V (a claim uv with v a partner of b is worth about n/q ordinary claims, and this appears in one turn), and without a growth condition the lemma is false (Proposition 3 there). Lemma 4 there gives a benchmark that does not jump.
   So the greedy rule loses nothing against any rule that is analysed with the same functionals and depends only on the position, and nobody has to know groups.
2. The per-pair version is too weak: for one pair ab the inequality (T) can get worse under a play a-k even with claims worth V_ij. "Late splitting": b plays into J1, a part of a set J of similar vertices, and the claims for b are spread over J. Later k takes partners in J \ J1 only. Then threats through k are wasted for ab. So the value of the BEST claims has to be used, for all weights on the pairs at the same time (a min-max statement).
3. For few dangerous pairs the best claims are worth much more: a claim aj with j a partner of b lowers S_ab by a full unit.
4. PROVED in greedy/greedy.tex, Theorem 9: (T) and all row inequalities together are not enough, for any beta > 2, not even if (T) is asked for only at pairs with large S. There are legal positions that satisfy all of them exactly and from which Breaker cannot keep (T). So part A alone cannot be carried over to the board through (T): more information about the position is needed.
Missing: a further functional that records how the closed sets came about (statement MS_beta in greedy/greedy.tex, Section 8).
