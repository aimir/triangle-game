# Referee report A: Sections 2-5 and Appendix A (rows), Sections 6-10 (board)

## Verdict

**No serious error found.** I derived every statement of this part again. All constants in Lemma B:load, Lemma B:fast and Theorem B:cal are right, Breaker's budget suffices, and I found no circle. The definition of a row with finitely many plays is sufficient for Sections 3, 4, 5 and Appendix A. There are five small gaps in the wording (S1-S5 below), each repaired by one sentence. One proof (Proposition B:pair) can be made clearly shorter.

What I did not check: the certified computer step of Proposition A:cert (only a floating-point test, see the end), and Sections 11-15 except for the question of circularity.

## Statements

| Statement | Verdict |
|---|---|
| Section 2, definition of a row, (R1)-(R4), lowering of the last state | correct; S1 |
| Fact 1; Lemmas A:few, A:hits, A:pay, A:coup | correct with finitely many plays, word for word |
| Lemma A:cor | correct (all three cases and both ranges, also w = y = 0) |
| Theorem A:main from A:cor and A:cert | correct |
| Appendix A, Steps 1-4 | correct; S2 |
| Section 6: threats, t*, (B:hyp), eta, beta', sigma, (B:g) | correct |
| (B:order) | consistent; no constant depends on a later one |
| Theorem B:cal, (B:C1), (B:C2) | correct, all constants |
| Bulk tests, row tests, cut-off | correct |
| Strategy, budget of steps (1)-(6), clocks, strip bound | correct |
| Lemma B:sets | correct |
| Lemma B:load | correct; S3, S4 |
| Lemma B:fast | correct |
| Lemma B:rep | correct; S5 |
| Lemma B:bulk | correct |
| Proposition B:pair | correct; shorter proof below |

## Serious errors

None.

## Points that were asked for

**Finite rows.** The proofs use only: (R2) at every level t <= x; the inequalities r <= 1 and rho >= h for the row and for the rows of its partners; and that a row stopped at a level t is a row. In A:pay (ii) the cut at m/10 may divide a block, which does no harm. The partner's row needs only (R1), (R2) and G <= 1, so (R3) has no infinite regress.

**Lemma B:load.**
- *Service:* Theta|W| <= (2/(eta q))|W| 4q + (|W|+|P|) ln^2 n gives |W| <= 2|P|/ln^3 n.
- *5q:* between two states less than q + rho q/2 + 42q/ln^2 n + 8 < 5q/2 pairs are closed, and each is in two loads.
- *4q:* 2l + q/ln^2 n + q + rho q/2 + 8 < 4q.
- *Recursion:* for m <= n - Gamma the m largest values can be taken among the n - Gamma vertices not served, whose values did not change in the service; the served ones are at least as large. If fewer than Gamma vertices are served, all b_t are 0 and there is nothing to prove.
- *m > n - Gamma:* A_n <= 5q/Gamma is the fixed point of its recursion, and A_m <= (n/m) A_n <= 2 A_n.
- *Harmonic sum:* the i-th step costs 5q/(1 + i Gamma) with 1 + i Gamma <= n. The total is at most (5q/Gamma)(ln n + 3) <= l (ln n + 3)/(2 ln n) <= l.
- *21q ln n and 42q/ln^2 n:* 2l Gamma <= 20 q ln n + 2l; the factor 2/ln^3 n gives 42q/ln^2 n.
- *Order of the induction:* the 5q for turn t uses the cost of step (6) in turn t-1 only; the cost in turn t uses the loads <= 4q, that is (a) for turn t-1. This is in order.

**Lemma B:fast.** For a fixed w the count is made over both windows s_w <= t < s_{w+2}. The claims for w and for w-1 are separate, so a full play for w does use up rho q/20 pairs that are w-fast. There are at most 5 nu n/theta such pairs at a vertex, so E <= 100 nu^{2/3} q/(rho beta). The map from the play xk to the last play at x before it is injective. The condition on nu depends on beta and rho only.

**Tests.** Every test is determined before the turn: clocks, S_t, loads and W_t are taken at the start of the turn, and all later data (times t_k, t_x, sets X, Y) are parameters, with at most n^{Cn} values. The tests of Lemma B:last vanish before s^0, so the partition of s^0 is known when it is needed. The movement is at most 5n + 4C_0 nq/ln^2 n for the bulk tests and C + n Theta/(l q) for the row tests.

**Circularity.** None. Theorem B:cal holds for any "other claims" (its proof never uses their number). Lemma B:sets uses only tests with V_F = 0. Lemma B:load uses only Lemma B:sets. The flags use only B:rep, B:bulk and B:pair, which hold for all sets and times at once.

**Uniform o(1).** The rates are 1/j for all bulk tests. They depend on the fixed constants only through finitely many kinds of tests and factors such as C_1. The number of flagged vertices is o(n)/xi.

## Small errors

**S1 (Section 2).** The range of t in (R2) is not stated, and Lemma A:hits uses that a row may be stopped at a level t.

Old: `Let $A_t=\br{D_a^t,G_t}$, $C_t=\br{E_t,H_a^t}$ and $\rho_t=\max\big(1-A_t-C_t,\,h(t)\big)$. Then`
New: `Let $A_t=\br{D_a^t,G_t}$, $C_t=\br{E_t,H_a^t}$ and $\rho_t=\max\big(1-A_t-C_t,\,h(t)\big)$. Then for all $0\le t\le x$`

Old: `The last state of a row may be lowered: if`
New: `If we stop a row at a level $t<x$, we get a row with the last state $(D_a^t,H_a^t)$. The last state of a row may be lowered: if`

**S2 (Appendix A, normalisation).** After the scaling E_t may vary inside an interval, and it is no longer the last state of a row. So the new objects are not rows. Only inequalities are used later, but the text should say so.

Old: `because $u$ and $v$ become smaller. We do this for both rows.`
New: `because $u$ and $v$ become smaller. We do this for both rows. (The new $E_t$ may depend on $t$ inside an interval and need not belong to a row. From now on we use only (R1), (R2) and the inequalities of these three lemmas.)`

**S3 (Lemma B:load, cost of a service).** The set W is defined with N_{t+1}, in the middle of turn t. Lemma B:sets(b) at time t+1 speaks about a turn whose step (6) is just being estimated.

Old: `By Lemma \ref{B:sets}(b) $\Theta|W|\le e(W,P)\le\frac8\eta|W|+(|W|+|P|)\ln^2n$.`
New: `Maker's move in turn $t$ raises $e(W,P)$ by at most $2$. So by Lemma \ref{B:sets}(b) for the time $t$ $\ \Theta|W|\le e(W,P)\le\frac8\eta|W|+(|W|+|P|)\ln^2n+2$.`

The conclusion |W| <= 2|P|/ln^3 n stays true.

**S4 (Lemma B:load(c)).** The lemma is stated for t < t*, but O^u_t is used at t = t* (definition of S^fr and Lemma B:Sup). The proof covers it.

Old: `together with the load of $x$ at the start of turn $t$. Then`
New: `together with the load of $x$ at the start of turn $t$; here $t=t^*$ is allowed. Then`

**S5 (after Lemma B:rep).** r_y is not defined for y = x and for pairs that are never closed.

Old: `$r_y=1+{}$the turn in which $xy$ is closed. Then`
New: `$r_y=1+{}$the turn in which $xy$ is closed ($r_y=\infty$ if this never happens, and $r_x=0$). Then`

## Places where an expert reader will stumble

1. **"finitely many plays" (Section 2).** A row has one play for each level t, and finitely many *blocks* of equal plays. Later "a play at level t" and "leave out the first m/10 of the plays" contradict the first sentence.
   Old: `describes finitely many plays. The interval $[0,x]$ is divided into finitely many intervals.`
   New: `describes a sequence of plays, one for each level $t\in[0,x]$, in finitely many blocks of equal plays: the interval $[0,x]$ is divided into finitely many intervals.`
2. **Step (3), two windows.** Lemma B:fast needs that a claim made for one w is not counted for the other.
   Old: `he claims $\lceil\rho q/20\rceil$ open $w$-fast pairs at $v$ (all, if there are fewer).`
   New: `he claims, one after the other, $\lceil\rho q/20\rceil$ open $w$-fast pairs at $v$ (all, if there are fewer).`
3. **Step (6), order of the services.** Add after `set $P(x)=\emptyset$.`: `All services of a turn use the loads at the start of the step, so their order does not matter.`
4. **(B:p1).** It is not said why the sum over O_{t+1}(x) may be replaced by the one over O_t(x), nor that one closed pair can count twice. Both are said in the shorter proof below.
5. **Notation.** `class` means a class of turns in Section 7 and a class of vertices from Section 6.2 on; j is the number of the former and later the index of a cell. I suggest "type of a turn" and another letter for ceil(ln ln n). The letters rho, l, sigma, theta, gamma also have different meanings in Part I and Part II; one sentence at the start of Part II would help.

## Suggestions that make the text shorter

**A. Proposition B:pair with one symmetric weight.** The four sums a, b, a', b' can be replaced by two. Up to "They cancel" the proof then reads as follows.

```latex
\begin{proof} For $T\le t^*$ let $\Phi_T$ be the sum of $W_{T_x}(x,y)$ over all $x\in X$, $y\in Y\cap O_{T_x}(x)$, where $T_x=\min(T,t_x)$. Then $\Phi_0\le|X||Y|$, since $Q_0=0$, and the left side is $\Phi_{t^*}$. In turn $t$ only the terms with $t<t_x$ change. An unordered pair $\{x,y\}$ occurs among them
\[\chi_t(x,y)=\one[x\in X,\,y\in Y,\,t<t_x]+\one[y\in X,\,x\in Y,\,t<t_y]\in\{0,1,2\}\]
times, and $\chi_t(x,y)=\chi_t(y,x)$. The weights do not decrease and $O_{t+1}(x)\subset O_t(x)$. So, with sums over unordered pairs,
\begin{equation}\label{B:p1}\Phi_{t+1}-\Phi_t\le-\sum_{xy\text{ a threat of turn }t}\chi_tW_t(x,y)+\sum_{xy\text{ open at }t}\chi_t(W_{t+1}-W_t)(x,y).\end{equation}
For an open pair $xk$ let
\[c_t(x,k)=\sum_{y\in O_t(x)\cap N_t(k)}\chi_tW_t(x,y),\qquad c'_t(x,k)=\sum_{y\in O_t(x)}\tD_t(k,y)\,\chi_tW_t(x,y).\]

\emph{The threats.} If Maker plays $\{x,k\}$, the threats are the pairs $xy$ with $y\in N_t(k)\cap O_t(x)$ and the pairs $ky$ with $y\in N_t(x)\cap O_t(k)$. So the first sum in \eqref{B:p1} is $c_t(x,k)+c_t(k,x)$.
```

- *The weights:* the paragraph stays as it is up to the bound for W_{t+1}. As chi_t W_t is symmetric, the two terms Delta(x,z)D(y,z) and D(x,z)Delta(y,z) give the same sum, and the second sum in (B:p1) is at most (beta_n g_t/n) times the sum of c'_t(x,k) + c'_t(k,x) over the free claims {x,k} of the turn, plus C.
- *They cancel:* the test is (c_t(x,k) + c_t(k,x))/(4 C_1 Lambda q). Lemma B:rep is used once for each of the two terms of chi_t: with r_y as in S5 for the first, and with the minimum of this and t_y for the second. The rest is unchanged.

I checked that this is the same count as in the printed proof: c = a + b and c' = a' + b'.

**B. Calibration for ordered pairs.** The construction "1/2(... + [x <-> k])" occurs in B:sets(b), B:rep, B:bulk (twice) and B:pair. Say it once after Theorem B:cal: "Let F_t(x,k) be a function on *ordered* pairs with values in [-1,1], determined before turn t. The theorem for 1/2(F_t(x,k)+F_t(k,x)) says that the sum of g F_T(x,k) over all ordered pairs (x,k) for which xk is a free claim differs from (n/q) sum_t (F_t(a_t,b_t)+F_t(b_t,a_t)), e_t = a_t b_t, by at most 2C_0 err_F, and the same for (B:C1)." Then all these tests can be written without the symmetric part and without the factors 1/2.

I looked for a shorter proof of Lemma B:load and found none. If the vertices are served in a fixed order or in the order of arrival, I see no bound for the loads, because a vertex can get about q closings per turn while it waits. The usual exponential potential does not work directly either: one load can grow by about q in one turn, while the inflow per service is only 5q/Gamma.

## Numerical checks (floating point, not rigorous)

- **Table:** all 19 lines satisfy (A:cond). Part (b) of Proposition A:cert holds on a grid of 2001 x 2001 points with a margin of at least 7e-4. A random search with local improvement over the four combinations of types found sup M - y_0 <= -2.6e-4 for every line.
- **Load game:** for n = 2000 and 20000, Gamma = 5, 20, 60 and three adversaries, the largest load was always below (5q/Gamma)(ln n + 3), at most 0.53 of it.
- **Proposition B:pair:** in simulated games with random plays and random free claims, random X, Y and random times t_x, the growth of the weights divided by the decrease from the threats was 0.995 (n = 250), 1.04 (n = 700, two runs only) and 0.996 (n = 1700). This confirms the factor beta_n g/n and the double counting.
