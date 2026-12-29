# Referee report on Part II and the appendix "Two proofs for Part II"

Scope: from "What Breaker has to achieve" to "Conclusion", plus the proofs of Lemma B:load and Lemma B:compact.
From Part I only (R1)-(R4), Theorem A:main (taken as true) and Fact 1 were used. No other fact of Part I is cited in Part II.

## 0. Verdict

**Part II is correct. I found no serious error, and no circularity.** All new pieces hold as stated, up to some small gaps
(one or two lines each) and notation that is missing for the marked row. Section 3 lists them with the repair.
Section 5 lists places where the text can be made shorter without losing anything; three of them are left-overs of the old version.

## 1. The new items, one by one

### 1.1 The critical time, (B:hyp), 1-S >= eta/2, constants: correct
* Z_0 = 0, so t* >= 1. For t < t* every open pair has Z_t < 1 - delta/2, hence (B:hyp), even with the slack delta/2 (not used).
* 1-S >= eta/2: if both levels are <= 1/4, S <= 1/2. Otherwise one level is > 1/4. On [1/4, infinity) the function h-bar is at least
  min(h(1/4), h(1-zeta/2)) = min(3/32, (1-zeta/2)zeta/4) >= min(3/32, zeta/8) = eta/2. Correct, but the text leaves this computation out.
* h-bar is needed (h itself would not do): on the board it is not known yet that levels stay below 1-zeta, and h(x) -> 0 for x -> 1.
* f_t = q(1-S_t(e_t)) is whole and >= eta q/2, since e_t was open at time t < t*. g_t <= 2/(beta eta) < C_0.
  Turns: <= nq/(eta beta_n) = half of T_0 nq. Degrees: 2.2/(eta beta_n) q <= Lambda q. Clocks <= T_1. All correct, none is tight.
* No circle: the strategy uses only the *number* delta(zeta). (B:hyp) is used only for t < t*: for f_t, in Lemma B:last(b) (plays t < t*),
  in (H) and in (B:m1) (turn T < t* of a free claim). Theorem A:main is applied only once, in Proposition B:rows(b), to limit objects.

### 1.2 Step (4) with Z: correct
At the time of step (4) the value of a pair that stays open is at least its Z_{t+1}, because later closings only lower S and do not change levels.
The increase caused by Maker's move is at most 1/q (S) + 1/(2q) (h-bar) <= 2/q; the partner's degree does not change, because the partner is still open.
The bound for the number of claims, 0.425 rho q + 7, is right.

### 1.3 The maximum in Lemma B:last(b) and F^3: correct
* F^3 has values in [0,1] by itself: S^fr >= 0 and 0 <= h-bar <= 1/8. No cut-off is needed.
* Movement: lambda_t(x) changes by 1/q in at most Lambda q turns, h-bar is Lipschitz. This adds at most Lambda/2 to V_F. The rest is as before.
* Use of (B:hyp): max(1-S^fr-m, h-bar) >= max(1-S^fr, h-bar) - m for m >= 0. This is what the text uses. The exceptional 3 sigma_n q plays cost at most Lambda each.
* Attack tried: Maker plays the partner k just before xk. This is Lemma B:fast. I checked its proof again, including the case that x is played in [u,t),
  the case that the turn u was a play at k, and both ways in which the pair can become fast. It is correct.

### 1.4 Convergence of levels (B:lev) and (H): correct
(B:lev) is (B:C2) for the n row tests 1[x in e], with err_F <= 72n/j + o(n), uniformly in x and t <= t*. In (H) the pair xy is open at the start of turn T < t*, so (B:hyp) applies.
S_T and the two levels may be replaced by S_n, lambda_n with an error whose average over the pairs is small, and (iv) gives the limit.
The mode of convergence of the levels of typical rows, L^1([0,1]; C[0,T_1]), is used in (H) and in (B:end) and is not stated (3.5).

### 1.5 (E*) with the maximum: correct
* First part (before s^0): the balance contains 1-S_T, and by (B:hyp) this equals max(1-S_T, h-bar(lambda_T(x*))). Second part: Lemma B:last(b) has the maximum already.
* The replacement S -> S*_n + e_n has the right direction in both parts, because z -> max(1-z, h-bar) is nonincreasing and 1-Lipschitz.
* mu*(y;.) is T-measurable in y (lambda* does not depend on y). So the conditional expectation of the bracket is the bracket with bars.
* The errors r_n^2 xi_n = 1/r_n and r_n eps'_n tend to 0. (B:m2) and (B:m3) are unchanged and correct; I checked the points a_i, the line "clock of k is 0", and the later claims yk.
* Degenerate case tried: s^0 = 0 and the marked row is played out in q turns while nothing else has happened. Then sigma* = 0, e_y = 0, Gamma*_y = [0,e_*] x {0}, M*_y = 0,
  and (E*) alone gives level <= 1-zeta. Everything stays consistent.

### 1.6 Lemma B:pair: correct
I proved it independently and then compared.
* Common path: for every s at most one of the two fibres is an interval, so Gamma_xy is a chain and is parametrised by c+c'. Correct also at s = 0 and s = sigma*.
* (B:HQ): H(nu_1)-H(nu_2) is the P-mass of the path piece (nu_1,nu_2]; the parts A and B are disjoint parts of P. The factors H^c(x,y) and H^{c'}(y,x) equal H(nu) except for countably many c, c', which M_xy, M_yx do not charge.
* From (B:HQ) to the exponential: Q is continuous and H is nonincreasing, so H e^{beta Q} is nonincreasing. One also needs Q(0) = 0 (3.2).
* (B:QM): correct. The exceptional null sets of z do not depend on nu, except "z does not jump at this time", which is harmless (null set for each nu, both sides continuous).
* "No common point of discontinuity" is really needed. In my discretised system the identity fails exactly when a marked play xz and a play yz have the same clock of z; in the limit this has measure 0 by Lemma B:limprop(a).
* Marked row: D_xz = D-bar_z, D_zx = D-bar_z with exchanged coordinates, M_yx = N_y. Everything used for it (strip bound, Gamma*, J_* and J_y disjoint) is available. The text should say so (3.3).
* The step at the end works for c' <= c'(nu), also if y jumps at tau_x(c). This is why the lemma can be used at every (c_0,c_0') in Gamma*_y in (b).

### 1.7 Normalisation and Proposition B:rows: correct
* The factors are right: <D> = lambda, <D_x,H_y> = int D H, 2<D_x,D_y> = beta int D D, <H> >= zeta^2.
* (R1): push-forward of the plays, density beta/2 * D with respect to 2/beta dz.
* (R2): r(j) = beta int rho dD_xj (E-part), int 2 E_s(j) H^s(j) ds = beta int H^c(x,j) M_xj(dc) (A-part). The B-part is dropped, hence "<=". At o it reads 1 <= 1. Correct for typical rows ((E),(H),(A)) and for the marked row ((E*),(A*)).
* Random partners: a play is a point (k,c,c'') with density D_xk(dc,dc'')dk. Two plays at levels s < t are independent, and (k(s),k(t)) has a density because D <= C_0 P, also for the marked row. So the exceptional sets of pairs are never met. This is the randomness that Part I allows ("the partner k(t) may be chosen at random").
* Levels versus clocks: lambda(x;.) may be constant on an interval while H^c still falls (closings by plays at the other endpoint). This happens for countably many levels only and does no harm, but for the *last* state one has to say which clock is meant (3.4).
* level <= 1-zeta: Fact 1 needs only (R1), G <= 1 and rho_t >= 1-A_t-C_t. It is true for every c and gives |1-lambda| >= zeta; continuity and lambda(x;0) = 0 finish. So h-bar = h. No circle.
* Partners are rows: k(t) is almost surely a typical point, c'' <= e_k, and (a) holds for k at every clock.
* (R3), (R4): the lemma is applied with the later clock on the left side. The time conditions are satisfied: tau_k(c''(t)) = tau_*(c(t)) <= tau_*(c_0) = tau_y(c'_0), and the mirror image. Correct for the marked row in both roles.

### 1.8 Conclusion: correct
* t_1 exists (Z_0 = 0). Z has to grow by more than delta/4 in steps of at most 2/q: more than delta q/8 plays, one end has delta q/16 of them.
* In each of these turns the claimed pairs number exactly ceil(rho q/20), since x*y* itself is a candidate that is left over. They are different, so |Y*| >= delta rho q^2/320 >= delta rho n/160.
* x* has an open pair at t*, so it is not flagged at s^0 (Lemma B:flag). y* need not be typical; only the y in Y* are used.
* (B:end), the distance to Gamma*_y (almost everywhere convergence, then in measure) and the Lipschitz property are right. 1-(3/4)delta-o(1) <= 1-delta+o(1) on a set of positive measure is the contradiction.
* The choice of beta, rho and the rounding are right.

## 2. The rest of Part II

Read line by line; correct.
* Theorem B:cal: all constants recomputed (16+2.4 < 23; 18.4c-0.7 < 0 for c <= 1/40; 23 -> 24 for (B:C2)).
* Lemma B:sets, Lemma B:load with its proof in the appendix, Lemma B:fast, Lemma B:rep, the three balances, Lemma B:flag, Lemma B:compact, facts (i)-(iv), Lemma B:limprop, (E), (A), (B), Lemma B:Sup, the sigma-algebra T: correct.
* No reference to a deleted section, to (H_beta) or to theta is left. All labels are defined. theta_n and the theta in Part I do not collide.

### Experiments (folder code/)
* limit_system.py: limit system with 24 typical kinds and one marked row; random play, "bursts" (one row played out at once), greedy play that maximises Z. The inequality of Lemma B:pair, tested for clocks of x and y taken at two different times, was never violated (the maximum of log H + beta Q was 0.0000 to four digits; the lemma says <= 0). Fact 1 with the extra point o was never violated.
* conv.py: M_xy and M_yx computed from the play lists by their definition with clocks. (B:QM) holds up to 2e-16 for 32 and 64 kinds, bursts and marked row included. For 16 kinds the error is 8e-4; it comes from equal clocks of z (see 1.6). The star at the marked row ends at level 0.698 = 1-zeta.
* potential.py: Phi_{t+1}-Phi_t <= q(m_{t+1}-m_t) in the proof of Theorem B:cal, with moving tests and an adversarial Maker: never violated.
These are sanity checks of the statements, not proofs.

## 3. Small errors and gaps (all repairable in a line)

3.1 **(B:strip) is stated for 0 <= a < b, but is needed for a < 0.** Lemma B:limprop(a) says "for all a<b" and "for each fixed c". The case c = 0 is used for lambda(x;0) = 0, for Q(0) = 0 and in (B:m3) ("nor the lines c'=0 and c''=0").
With a >= 0 the pairs closed in turn 0 (clock 0) are not counted. The bound is true for a < 0 with the same proof. *Repair:* write "true for every x and all real a < b".

3.2 **Lemma B:pair, "Then H e^{beta Q} is nonincreasing and H <= e^{-beta Q}".** *Repair:* "Q is continuous, H(0) <= 1, and Q(0) = 0 by Lemma B:limprop(a) for the row y. So He^{beta Q} is nonincreasing and H <= e^{-beta Q}."

3.3 **The list of abbreviations at the start of Section "The limit consists of rows" is incomplete.** For the marked row the proofs also use E_xy, A_xy, B_xy, D_yx (that is D_zx), S(x,y;.), M_xy, M_yx, Gamma_xy, and Lemma B:limprop for the row x. *Replacement:*
> In this section $x$ is a point of $[0,1]$ or the marked row. In the second case $P_{xy},D_{xy},E_{xy},A_{xy},B_{xy}$ mean $\bar P_y,\bar D_y,\bar E_y,\bar A_y,\bar B_y$, and $P_{yx}$, $D_{yx}$ are $P_{xy}$, $D_{xy}$ with exchanged coordinates. $S(x,y;\cdot)$, $M_{xy}$, $M_{yx}$, $\Gamma_{xy}$ mean $S^*(y;\cdot)$, $M^*_y$, $N^*_y$, $\Gamma^*_y$, and $D^c(x,\cdot)$, $H^c(x,\cdot)$, $\tau_x$, $J_x$, $e_x$, $\la(x;c)$ mean $\bar D^c$, $\bar H^c$, $\tau_*$, $J_*$, $e_*$, $\la^*(c)$. With this notation Lemma \ref{B:limprop} and (A), (B) hold for the marked row and almost every $y$ (Lemma \ref{B:eqmark}).

3.4 **Proposition B:rows(a).** (i) The formula behind (R2) is not written down; the factor 2/beta is the place where a reader will get stuck. (ii) At the last level the clock must be c_0. (iii) Fact 1 is used before the level is known to be <= 1. *Replacement for the middle part:*
> For all but countably many $t$ the clock $c(t)$ is determined by $t$; for the last level we take $c=c_0$. [...] Let $r^t_x(j)=\beta\int_{[0,c(t)]\times[0,T_1]}\rho\,\dd D_{xj}$. As $\Omega$ has the density $\frac2\beta$ on $[0,1]$, $\br{r^t_x,\varphi}=2\int\!\!\int\rho\varphi(j)\dd D_{xj}\dd j=\int_0^t2\rho_s\varphi(k(s))\dd s$, so this is the density of the free claims in (R2). [...] The proof of Fact 1 uses only (R1), $G_t\le1$, (R2) with $\rho_t\ge1-A_t-C_t$, and not that the level is at most $1$.

3.5 **Mode of convergence of lambda_n(x;.).** After (B:lev), at the definition of lambda(x;c), add: "in $L^1([0,1];C([0,T_1]))$, by (ii) and (B:strip)". This is used in (H) and in (B:end).

3.6 **N_y and N*_y.** (B*) and "Moreover" define N_y; (B:m3) and the text after it use N*_y. *Repair:* write N*_y everywhere (also in the proof of Lemma B:pair).

3.7 **"The last two windows of one row":** "window" is not defined anywhere. *Repair:* after the definition of s_w: "The turns $s_w\le t<s_{w+1}$ are the $w$-th window."

3.8 **"Then tau_x maps [0,e_x] onto [0,sigma*]..."** now stands after (B:lev) and seems to follow from it. It belongs directly after the definition of sigma* and e_x. Move (B:lev) behind it.

3.9 "The plan is to use them such that *every* vertex of the board gives a row": should be "almost every vertex, and the critical one".

3.10 The status paragraph says that only the author checked the draft, the author line says "written and refereed". One of them should be changed.

## 4. Where a human reader will stumble

4.1 **Letters with two or more meanings.** The worst ones, in order:
* **Z**: Z_t(x,y) is now the central quantity, and Z^i_F is the discrepancy in the proof of Theorem B:cal. Rename the latter to X^i_F.
* **A_t, C_t, E_t** (Part I) and the measures **A_xy, B_xy, E_xy** meet in the proof of Proposition B:rows, together with the expectation E[.|T] and the number E in Lemma B:fast. Suggestion: P^f_xy (free), P^1_xy (closed by a play at the first vertex), P^2_xy (at the second). Then the first line of Lemma B:eqmark reads P^f+P^1+P^2 <= P and explains itself. The equations (E), (A), (B) can be called (P^f), (P^1), (P^2); this also removes the clash with "(B) Bulk tests" and with (R1)-(R4) versus "(R) Row tests".
* **h**: the function x(1-x)/2; also a test function in the definition of the box norm and in fact (i), an interval length ("let h -> 0"), and an index in the products. Use chi, epsilon, m.
* **j**: the slow sequence ln ln n; also a kind in Proposition B:rows ("almost every j in [0,1]"). Use z there.
* **sigma**: sigma_n, sigma^w_v, the signs sigma_k, sigma*. Rename the signs. **K**: the square and a set in Appendix B. **b_i** (rationals) and b^i (points of cells).
* K = [0,T_1]^2 is defined inside fact (iv), although all later sections use it. Define it at the start of the section.

4.2 **A table of the limit objects** would help more than any other change. All of it is in the text, but spread over four pages:

| symbol | meaning on the board | first/second clock |
|---|---|---|
| P_xy | xy closed | c^x, c^y at the turn of closing |
| E_xy, D_xy | xy free claim, weight 1 or g | same |
| A_xy, B_xy | closed by a play at x, at y | same |
| D^c(x,y), H^c(x,y) | tilde-D and open pairs when the clock *of the first argument* is c (not symmetric) | |
| star | row of x*, weak limit | |
| bar | star, averaged over vertices y of the same kind (conditional expectation given T) | |

4.3 **Why clocks?** Nowhere explained. Proposed sentence after the definition:
> Time and level are not good parameters for a row: a row can be played out while the time hardly changes, and many pairs at $x$ can be closed while its level stands still. The clock moves with both. So everything in the row of $x$ is a Lipschitz function of $c_x$ (this is \eqref{B:strip}), and this survives in the limit.

4.4 **What are steps (3)-(6) for?** Since the old list of steps was deleted, the reader learns this only pages later. Add after the list:
> Step (3) is used only for Lemma \ref{B:fast} and Lemma \ref{B:last}(b), step (4) only in Section \ref{B:secend}, step (5) only for Lemma \ref{B:flag}, and step (6) only for Lemma \ref{B:load}, that is, to keep the movement of the tests small.

4.5 **Why is there a maximum in (B:last)(b) and (E*)?** The reader will ask why (H) is not enough. Add before Lemma B:last:
> For the critical vertex we shall know $S$ only from above, by $S^{fr}$ and later by $S^*$. So the lower bound $\bar h$ for $1-S$ would be lost if we did not carry it along; this is the reason for the maximum in (b).

4.6 **Why h-bar?** Add at its definition: "On the board we do not know yet that all levels stay below $1-\zeta$, and near level $1$ the function $h$ would give Breaker no free claims. In the limit all levels turn out to be at most $1-\zeta$, and there $\bar h=h$." Also give the computation for eta: "...otherwise use (B:hyp) and $\bar h\ge\min(\frac3{32},\frac\zeta8)$ on $[\frac14,\infty)$."

4.7 **The sigma-algebra T** appears without motivation. Add:
> Vertices $y$ of the same kind may be treated differently in the row of $x^*$, and our tests $\psi_{p,z}$ cannot see this. So the inequalities for the row of $x^*$ hold only on average over vertices of the same kind. $\cT$ is the $\sigma$-algebra of the ``kinds'', and a bar means this average. This is enough, because $S^*$ contains the row of $x^*$ only through such averages.

4.8 **Lemma B:pair, the path.** Say what nu is: "On the board $\nu$ is the sum $c_x(t)+c_y(t)$ of the two clocks." For nu' the sum of three clocks. Then the paragraph is easy to follow.

4.9 In the Conclusion say why x* and not y* can be treated: "Nothing is known about $y^*$ except that it is the other end; we only use the pairs $x^*y$, $y\in Y^*$, and almost all of these $y$ are typical."

4.10 One display is too wide (Normalisation, last line, about 16pt).

## 5. Simplifications that lose nothing

5.1 **Step (4): "the largest Z" is not needed.** The conclusion uses only that x*y* is a candidate that is left over, so that ceil(rho q/20) pairs with value >= 1-(3/4)delta were claimed. Any choice among the candidates will do. *Replacement:*
> \item[(4)] \emph{Large $Z$.} For $v=a,b$ he claims $\lceil\rho q/20\rceil$ open pairs $vy$ with $Z\ge1-\frac34\delta$ (all, if there are fewer). Here $Z$ is computed with Maker's graph after his move and with the pairs that are open after steps (1)--(3).

and in "How the proof goes": "because Breaker claims pairs with a large $Z$ at $x^*$ whenever $x^*$ is played".

5.2 **(H) can be merged into (E).** On the board 1-S_T = max(1-S_T, h-bar(lambda_T(x))) by (B:hyp). So prove at once
> (E) $E_{xy}\ge\beta\max\big(1-S(x,y;\cdot),\bar h(\la(x;c))\big)D_{xy}$ ($c$ is the first coordinate).

The proof changes by one sentence: "by (B:hyp) we may write this maximum for $1-S_T$, and replace $\la_T(x)$ by $\la_n(x;c^x)$". Then (E) and (E*) have the same form, (H) disappears, and in Proposition B:rows the sentence "By (H) ... so (E), resp. (E*), says in both cases" becomes "(E), resp. (E*), says $E_{xk}\ge\beta\rho_tD_{xk}$".

5.3 **The cells I in Lemma B:rep and I' in the threat test are never used** (left-over). Lemma B:rep is applied only with I = [0,infinity), and Delta^A(psi;I) contains one cell only; Delta^B follows by the symmetry sum u Delta^B(psi;I') = sum psi Delta^A(u;I'). So: drop Y_I(t) and "Also I=[0,infinity) is allowed", put B_t = O_t(x) cap Y in Lemma B:rep, use
$F_t(\{x,k\})=\frac1{2\Lambda q}(\one_X(x)\one[c_x(t)\in I]|N_t(k)\cap O_t(x)\cap Y|+[x\leftrightarrow k])\one[t<s]$, and delete the sentence about the sets A_t. In the proof of Lemma B:rep the sets B_{t'} are then given by Y and one time for every y.

5.4 **eta appears only as eta/2** (left-over from the old hypothesis). Put $\eta=\min(\frac3{32},\frac\zeta8)$, so $1-S_t\ge\eta$, $f_t\ge\eta q$, and
$C_0=\frac1{\eta\beta}$, $\Lambda=2C_0$, $T_1=3C_0+1$, without T_0: there are at most $\frac{n^2/2}{\eta q}+1\le C_0nq$ turns, $|N_t(x)|\le\frac{1.1n}{\eta q}\le\Lambda q$, and Lemma B:sets(b) holds with $\frac2{\eta q}$ in place of $\frac5{\eta q}$. In (B:kern) the factor $\frac1{2T_0}$ becomes $\frac1{C_0}$. Two constants fewer.

5.5 **The paragraph "Use" after Theorem B:cal** can be cut to half if the game is stopped at t*. *Replacement for "All tests are used only before t* ... Two cases occur":*
> We only follow the game up to $t^*$, so ``every time'' means every time $\le t^*$. A test must have values in $[-1,1]$ for every history. For two of the tests below (those with the factor $\frac1{\Lambda q}$) this needs $|N_t(x)|\le\Lambda q$, which is Lemma \ref{B:sets}(a). Therefore we cut these two off at $1$; this does not increase their movement. There is no circle: Theorem \ref{B:cal} holds for the cut-off tests, the tests in the proof of Lemma \ref{B:sets} need no cut-off, and by this lemma the cut-off never takes effect. The bounds for $V_F$ follow from Lemma \ref{B:load}, whose proof uses only Lemma \ref{B:sets}. Two cases occur.

(For the last index put $F_{t^*}=F_{t^*-1}$; this value is never used. I checked all tests: F' = F(1-S_t) and F^3 are in [0,1] without cut-off, because S_t < 1 before t*.)

5.6 **Optional: (B:QM) without the common path of three rows.** The present proof is right, but the product rule is trivial on the board, and the three-row path with its two kinds of exceptional sets can be avoided:
> On the board let $Q_n(x,y;t)=\frac1n\sum_z\tD_t(x,z)\tD_t(y,z)$. The term of $z$ appears when the later one of the pairs $xz$, $yz$ is claimed. So
> $$Q_n(x,y;t)=\frac1n\sum_{z:\,xz\text{ free},T<t}g(xz)\tD_T(z,y)+\frac1n\sum_{z:\,yz\text{ free},T<t}g(yz)\tD_T(z,x)+R,$$
> where $0\le R\le\frac{C_0^2}n\#\{z:xz,yz\text{ claimed in the same turn}\}$. For every $x$ the mean of $R$ over $y$ is at most $3C_0^2q/n$. The two sums are $M^n_{xy}([0,c_x(t)])$ and $M^n_{yx}([0,c_y(t)])$ up to $O(q/n)$, where $M^n$ is formed with $D_n$. Divide the clock of $z$ into short intervals as in the proof of \eqref{B:m3} and use \eqref{B:strip} and (iii), for the marked row (ii). This gives $M^n_{xy}([0,c])\to M_{xy}([0,c])$ and $Q_n\to\int D^cD^{c'}$ for almost every $(x,y)$, uniformly in the clocks, along a subsequence. Let $t$ be the last time with $c_x(t)+c_y(t)\le\nu$. Every limit point of $(c_x(t),c_y(t))$ lies on $\Gamma_{xy}$ and has the sum $\nu$. So it is $(c(\nu),c'(\nu))$.

It is about as long, but it uses only arguments that occur elsewhere in the paper, and a combinatorial reader sees at once why it is true. For the marked row D* may be replaced by D-bar as in Lemma B:eqmark, since the other factor is T-measurable in z.

5.7 Smaller: C_0 = 3/(beta eta) could be 2/(beta eta) = T_0 even without 5.4. The factor 2 in 1/(2T_0) is not needed. In Lemma B:load(a) "loads at most 3q" holds with a lot of room.

## 6. Attacks that failed (for the record)

* Marked row played out in q turns, at the start, in the middle, or just before t*: covered by J_*, by s^0 and by the degenerate case in 1.5.
* Partners played out just before they are used: step (3), Lemma B:fast.
* Many pairs with the same clock: at most 3q pairs at a vertex per turn, and the clock is strictly increasing; the strip bound survives in the limit.
* Two rows that jump at the same time: possible for x* and y*, but not for x* and a set of y of positive measure, and only the latter is used.
* A level above 1-zeta/2 on the board before t*: allowed by the text (h-bar), excluded only in the limit. An atypical y may have such a level; only o(n) of them exist.
* Z grows through the level and not through S: counted in the bound 2/q; h-bar may also decrease, which does not matter for t_1.
* Closings by steps (3)-(6) that are neither free claims nor threats: they are in P but not in E, A, B. The inequality E+A+B <= P has the right direction.
