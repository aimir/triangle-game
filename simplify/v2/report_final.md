# Last check of the final text

Compared: `sqrt2.tex` with `refereed_version.tex`, passage by passage; the two referee reports, item by item; then one complete reading from beginning to end.

## 1. Verdict

**The proof is still correct after the changes. There is no serious error.** All changed constants are right. The changes brought in one small gap, in the bookkeeping of the tests (S1); one sentence repairs it.

Three small errors should be repaired before the replacement (S1-S3). There are also five places where a symbol or a definition is not clean (N1-N5), and some sentences that mislead a reader (Section 5). Every repair is short, and none changes the structure of the proof.

## 2. What was recomputed

| Changed item | Result |
|---|---|
| eta = min(3/32, zeta/8) | correct: h(1/4) = 3/32, h(1-zeta/2) >= zeta/8, h-bar is concave on [0,1-zeta/2] and then constant; both levels <= 1/4 gives S <= 1/2 |
| C_0 = 1/(eta beta), g_t <= C_0 | correct, because beta_n >= beta |
| number of turns | n^2/(2 eta q) = nq/(2 eta beta_n) <= (C_0/2) nq, so C_0 nq has a factor 2 to spare |
| degree bound | 1.1 n/(eta q) <= 1.1 C_0 q <= Lambda q = 2 C_0 q |
| T_1 = 3C_0+2 | clocks are at most C_0+2C_0+1 |
| tau/C_0 in [0,1] | correct, by the number of turns |
| Lemma B:sets(b) with 2/(eta q) | correct; the left side is (eta q/2) e(X,Y), the main term is (1+100/j)/(eta q), so 2 leaves room |
| load proof with 6/eta | correct: (2/(eta q)) * 3q; then \|W\| <= 2\|P\|/ln^3 n |
| step (4) without "largest" | correct: x\*y\* is itself a candidate that is left over, so exactly ceil(rho q/20) other pairs are claimed; the count 0.425 rho q + 7 is unchanged |
| cells removed from Lemma B:rep and the threat test | correct; no later use needs them, and Delta^B follows by the symmetry as stated |
| (L1) with the maximum, (H) removed | correct; 1-S_T equals the maximum by (B:hyp) in the turn T < t\* of the claim, and only h-bar(la(x;c)) is needed later |
| meaning of P_xy, M_xy, ... for the marked row | correct; N\*_y is M_yx with the exchanged coordinates, and (L3\*) is (L3) |
| Proposition B:rows(a), new middle part | correct: beta * (2/beta) = 2 gives the density of the free claims in (R2), and (beta/2) D^{c''} gives 2E_s; the use of Fact 1 before the level is known to be <= 1 is justified as written |
| Appendix A, (A:cond) | holds for all 38 rows (exact arithmetic), with alpha_1 > 0 and l+omega z > 0 |
| Appendix A, Step 3 | correct; derivative of the bracket of T' is right; U', V' are numbers that the replacement of f does not touch |
| Appendix A, Step 4 | correct; checked by hand and on 400,000 random points |
| Appendix A, Step 5, both reductions, the sentence on t=1 | correct |
| Proposition A:cert(b), end of the proof of Theorem A:main | correct, and it is what the programs check |
| Lemma A:cor, added comparisons | correct |
| all other proof steps | only renamed; the renaming is consistent |

Values of tests in [-1,1]: correct for all tests except for the functions that contain a clock, see S1.

Programs: the second set was run again: all 19 x 4 cases proved, the triangle is covered by 1330 squares, the linear conditions hold, the table in the text equals `table.txt`. (Note added later: the run of the first program was not finished when this report was written. It could not decide line 19; see item 38 in the README.)

The text compiles without warnings, all references are defined, and the PDF belongs to this text.

## 3. Small errors

**S1 (paragraph "Use" after Theorem B:cal; small, but it is a gap in the logic).** The text says that only two tests need a bound that is not known in advance. This is not true. The functions (B:kern) contain c_y(s)/T_1 and phi_i(c^z,c^y), and phi_i is defined only on [0,T_1]^2. So they need c <= T_1, which is again Lemma B:sets(a). They enter the tests F^2, F^3, F^4 of Lemma B:last through psi. The refereed version covered $c_y(s)/T_1$, because it cut off every test that needs it; the shorter text proposed in the second report lost this case. (The new text also says "with $\Lambda q$ in the denominator", because the threat test has the factor 1/(2 Lambda q).)

Old:
```
For two of the tests below, those with the factor $\frac1{\Lambda q}$, this needs $|N_t(x)|\le\Lambda q$, which is Lemma \ref{B:sets}(a). Therefore we cut these two off at $1$; this does not increase their movement.
```
New:
```
For two of the tests below, those with $\Lambda q$ in the denominator, this needs $|N_t(x)|\le\Lambda q$, and the functions \eqref{B:kern}, which occur in some tests, need $c_x(t)\le T_1$. Both bounds are in Lemma \ref{B:sets}(a). Therefore we cut the two tests off at $1$, and in \eqref{B:kern} we read every clock $c$ as $\min(c,T_1)$; this does not increase the movement.
```

**S2 (after Theorem B:cal, idea of the proof; the explanation is wrong, the proof is right).** "So Maker's next play lowers Phi at least by as much as the last claims have raised it" is false in general: the claims of turn t count f_t times, the next play counts f_{t+1} times, and f_{t+1} can be much smaller. The proof does something else: it shows that Phi - qm does not grow.

Old:
```
For each open pair $e$ let $G(e)$ be the amount by which a free claim at $e$ would increase $\Phi$; a play of Maker at $e$ decreases $\Phi$ in the same proportion. Breaker claims the pairs with the smallest $G$. Then all pairs that stay open have a larger $G$. So Maker's next play lowers $\Phi$ at least by as much as the last claims have raised it, up to the small amount by which $G$ has changed in between.
```
New:
```
For each open pair $e$ let $G(e)$ be the amount by which a free claim at $e$ would increase $\Phi$; a play of Maker at $e$ in a turn with $f$ free claims decreases $\Phi$ by $fG(e)$. Breaker claims the pairs with the smallest $G$. Let $m$ be the smallest $G$ before the turn and $v$ the largest $G$ of a pair that he claims. Then the turn raises $\Phi$ by at most $f(v-m)\le q(v-m)$, and afterwards all open pairs have $G\ge v$, up to the small amount by which $G$ has changed. So $\Phi-qm$ does not grow. As $qm$ is at most a small multiple of $\Phi$, $\Phi$ stays bounded.
```

**S3 (Section 1.3, last sentence; wrong statement).** Part II also uses the proof of Fact 1, in Proposition B:rows(a).

Old:
```
The statement which Part II uses from Part I is Theorem \ref{A:main}, and nothing else.
```
New:
```
From Part I, Part II uses only Theorem \ref{A:main} and, once, the short computation of Fact 1.
```

## 4. Definitions and notation

No old notation is left in the formulas of Part I and Appendix A: no q or g as a function of the row b, no unprimed quantity that should have a prime, no E_xy, A_xy, B_xy, (E), (A), (B), (H), T_0, N_y. The letters sigma and V have several meanings, but no argument mixes two of them in a way that could confuse. The following should be changed.

**N1 (definition of a row; item W5 of the first report was handled only in part).** E_t >= 0 and 0 <= G_t <= 1 must be part of the definition. The row of the partner has to satisfy only (R1) and (R2), and Fact 1 and Lemma A:pay are applied to it. Also the word "almost" was deleted, but in Proposition B:rows the partner k(t) is defined only for almost every t. (Then (R3) and (R4) are required for almost all s<t and almost all t; the proofs use only integrals over t.)

Old:
```
and for every $t$ of a \emph{partner} $k(t)\in\Omega$ and of two functions $E_t,G_t$ on $\Omega$.
```
New:
```
and for almost every $t$ of a \emph{partner} $k(t)\in\Omega$ and of two functions $E_t\ge0$ and $0\le G_t\le1$ on $\Omega$.
```

**N2 (proof of Proposition B:rows(a)).** In the integral that defines r_x^t(z) the symbol rho has no index and is not defined as a function on K; moreover rho is the fraction of the other claims in Part II.

Old:
```
By (L1) the first term is at least $r_x^t(z):=\beta\int_{[0,c(t)]\times[0,T_1]}\rho\dd D_{xz}$. As $\Omega$ has the density $\frac2\beta$ on $[0,1]$, $\br{r_x^t,\varphi}=2\int\!\!\int\rho\,\varphi(z)\dd D_{xz}\dd z=\int_0^t2\rho_s\varphi(k(s))\dd s$;
```
New:
```
Let $\varrho_z(c,c'')=\max\big(1-S(x,z;c,c''),\bar h(\la(x;c))\big)$; this is the number $\rho_s$ of the play $(z,c,c'')$, if $s$ is its level. By (L1) the first term is at least $r_x^t(z):=\beta\int_{[0,c(t)]\times[0,T_1]}\varrho_z\dd D_{xz}$. As $\Omega$ has the density $\frac2\beta$ on $[0,1]$, $\br{r_x^t,\varphi}=2\int\varphi(z)\int_{[0,c(t)]\times[0,T_1]}\varrho_z\dd D_{xz}\dd z=\int_0^t2\rho_s\varphi(k(s))\dd s$;
```

**N3 (proof of (B:m1); new collision).** The points b^i were renamed xi_i, but xi_n is the threshold for flags and occurs three lines above in the same proof. In "choose $r$, numbers $\xi_i\in I_i$" and in "$|\varphi(\xi_i,c')-B_i(c'/T_1)|\le\kappa_0$" write `c_i` for `\xi_i`.

**N4 (the three balances; left-over).** Delta^A and Delta^B still carry the old names of the measures, which are now P^1 and P^2, and Delta^F belongs to P^f. Write `\Delta^{\mathrm f}`, `\Delta^1`, `\Delta^2` for `\Delta^F`, `\Delta^A`, `\Delta^B` everywhere (definition, Lemma B:bulk, Lemma B:eqbulk, Lemma B:eqmark). Not a mathematical problem.

**N5 (Appendix A, two places).** (i) In Part I a prime means "of the row b", but the last lines of Step 5 use Phi'' for the second derivative. (ii) "the square 0 <= y <= x <= 1" is a triangle.

Old:
```
they divide the square $0\le y\le x\le1$ into smaller and smaller squares until for each of them one of the listed bounds works on the whole square. For this they use that $\Phi$ is convex, as $\Phi''\ge2\sigma-(K-\alpha)\ge0$.
```
New:
```
they divide the unit square into smaller and smaller squares until for each square that meets the triangle $y\le x$ one of the listed bounds works on the whole square. For this they use that $\Phi$ is convex; its second derivative is at least $2\sigma-(K-\alpha)\ge0$.
```

## 5. Sentences that mislead or are hard to follow

**W1 (Section 2.1, first item; item W3 of the first report was handled only in part).** After the play ak the free claims go between the two groups, not to the vertex a. As written, a reader will object that a does not lose all these pairs.

Old:
```
\item For each new edge Breaker has $q(1-S_{ak})$ \emph{free} claims. They close $q^2(1-S_{ak})\dd x$ pairs between $a$ and the group $k$.
```
New:
```
\item After each new edge between the group of $a$ and the group $k$ Breaker makes $q(1-S_{ak})$ \emph{free} claims between these two groups. Every vertex of the group of $a$ gets $q\dd x$ such edges. So on average each of them, and in particular $a$, loses $q^2(1-S_{ak})\dd x$ pairs to the group $k$.
```

**W2 (Section 2.2, comment on (R3)).** The exponential is never explained. A reader expects "a common neighbour closes the pair", that is 0 and not exp(-2<E_s,E_t>).

Old:
```
(R3) says that the pair of two partners is closed at least by the hits: each common neighbour would complete a triangle.
```
New:
```
(R3) says that the pair of two partners is closed at least by the hits: each common neighbour would complete a triangle. On the board two such vertices have on average $2\br{E_s,E_t}$ common neighbours, which is a bounded number, and each new one closes its share of the pairs that are still open. This gives the exponential function.
```

**W3 (Section 1.3, after the list).** Fact 1 is not a lemma, Fact 2 has two, and Section 4 uses only three of the facts.

Old:
```
Each of these is one lemma with a short proof (Section \ref{A:facts}). In Section \ref{A:corner} we combine them by hand in the critical case,
```
New:
```
Each of these has a short proof (Section \ref{A:facts}). In Section \ref{A:corner} we combine the first three by hand in the critical case,
```

**W4 (roadmap in Part II, "One exceptional vertex").** The reason for the number cn is missing.

Old:
```
if $Z$ is nearly $1-\frac\delta2$ for one pair $x^*y^*$ at the critical vertex $x^*$, then it is nearly as large for $cn$ other pairs $x^*y$, because Breaker claims pairs $x^*y$ with a large $Z$ whenever $x^*$ is played.
```
New:
```
before $Z$ can grow from $1-\frac34\delta$ to $1-\frac\delta2$ for a pair, one of its ends must be played at least $cq$ times. We call this end $x^*$. Each time Breaker claims $cq$ other pairs $x^*y$ with $Z\ge1-\frac34\delta$. So there are $cn$ such pairs (with another $c$).
```

**W5 (Section "The marked row", first paragraph).** The text calls D\*_y an average over the vertices of the same kind, and later the bar is introduced as exactly this average. Then the bar seems to do nothing. D\*_y is only a local average.

Old:
```
(In general the convergence is not strong, and $D^*_y$ is an average over vertices of the same kind as $y$.)
```
New:
```
(In general the convergence is not strong: $D^*_y$ is an average over the vertices next to $y$ in the numbering. These are not all vertices of the same kind.)
```

**W6 (Section "The last two windows").** S\* is not the limit of S^fr; by Lemma B:Sup it is an upper bound.

Old:
```
by $S^{fr}$ and later by its limit $S^*$.
```
New:
```
by $S^{fr}$ and later by $S^*$ (Lemma \ref{B:Sup}).
```

**W7 (Section "Bulk statements", after the definition of S(x,y;c,c')).** D^c and H^c are not symmetric; this matters in (L2), where D^{c''}(k,y) has the clock of k. It was suggested in the second report (4.2) and not taken over.

Old:
```
These are the rows of $x$ and $y$ at the times when their clocks are $c$ and $c'$.
```
New:
```
These are the rows of $x$ and $y$ at the times when their clocks are $c$ and $c'$. In $D^c(x,y)$ and $H^c(x,y)$ the number $c$ is always a clock of the first argument, so these functions are not symmetric.
```

**W8 (proof of Lemma A:pay, (i)).** The mean <E_s,E_t> cannot be excluded from being large; the functions are cut.

Old:
```
We only have to exclude that $\br{E_s,E_t}$ is large.
```
New:
```
But $\br{E_s,E_t}$ can be large. So we first replace $E_t$ by a smaller function.
```

**W9 (Appendix A, Step 3).** "becomes" is not right, because Step 2 is an estimate; and the list has two items, not three.

Old:
```
Then the integral in \eqref{A:sum}, without the terms with $C_t$, becomes $\int T(t,\rho_t)\dd r$ with $g=f'$ and
```
New:
```
By Step 2 the integral in \eqref{A:sum} is at most $-\alpha_1\br{c_0}$ plus the mean over $j$ of $\int T(t,\rho_t)\dd r$, with $g=f'$ and
```
Old:
```
Three replacements make the sum larger or leave it unchanged.
```
New:
```
The following replacements make the sum larger or leave it unchanged. (The numbers $U,V,U',V'$ are fixed from now on.)
```

**W10 (Appendix A, after (A:M)).** Since "Let tau = ..." was deleted, it is not said what T, tau and tau' are in (A:M).

Old:
```
Here $0\le V\le U$, $0\le f\le e^{-U}$, and $g=f'$ in $T$.
```
New:
```
Here $T$ and $\tau$ belong to the type of the plays of $a$ and $\tau'$ to that of $b$; $0\le V\le U$, $0\le f\le e^{-U}$, and $g=f'$ in $T$.
```

**W11 (Appendix A, Step 5).** The two eliminations are packed into one sentence.

Old:
```
Some variables can be eliminated by hand. The terms with $V$ are concave in $V$; so the best $e^{-V}$ is $\gamma(e^{-U'}-f')\tau'/\alpha_1$, or the nearest point of $[e^{-U},1]$ if this number is outside. Or one can keep $V$ and $V'$: for type A the best $t$ is explicit, with $\kappa=K-\alpha$ and $Q=N(g)+\gamma'V'$ the largest value of $\frac\kappa2t-\frac Q{2(1-t)}$ is $\frac\kappa2-\sqrt{\kappa Q}$ if $Q\le\kappa$ and $-\frac Q2$ otherwise; then the terms with $e^{-U}$ are concave in $e^{-U}$, so that the best $U$ is explicit, too, and only the four variables $f,f',V,V'$ remain.
```
New:
```
Some variables can be eliminated by hand, in two ways.

\emph{First way.} The terms with $V$ are concave in $V$. So the best $e^{-V}$ is $\gamma(e^{-U'}-f')\tau'/\alpha_1$, or the nearest point of $[e^{-U},1]$ if this number is outside. For each row the variables $e^{-U}$, $fe^U$ and, for type A, $t$ remain.

\emph{Second way.} Keep $V$ and $V'$. For type A the best $t$ is explicit: with $\kappa=K-\alpha$ and $Q=N(g)+\gamma'V'$ the largest value of $\frac\kappa2t-\frac Q{2(1-t)}$ is $\frac\kappa2-\sqrt{\kappa Q}$ if $Q\le\kappa$, and $-\frac Q2$ otherwise. After that the terms with $e^{-U}$ are concave in $e^{-U}$, so the best $U$ is explicit, too. Only the four variables $f,f',V,V'$ remain.

```

**W12 (Status).** (i) The first paragraph is about an older version that the reader does not know; two sentences can go. (ii) "that tried to prove every statement before it compared its proof with ours" is documented for Part I, but the report on Part II says it only for one lemma. (iii) The text cites `check/report_final.md` and a folder `old/`; both must exist at these places when the text is published.

Old:
```
which other AI agents had refereed several times. Part I is new here, and Part II now uses it directly, without the detour through finite games that the old version needed.
```
New:
```
which other AI agents had refereed several times.
```
Old:
```
that had not taken part in writing it and that tried to prove every statement before it compared its proof with ours (
```
New:
```
that had not taken part in writing it (
```

**W13 (roadmap in Part II, "The limit").** The rows are obtained only in Section "rows", not in the two sections named here, and (R4) is stated there only for the row of x\* and typical y.

Old:
```
In the limit almost every vertex becomes a row with (R1)--(R3), and almost every pair of vertices satisfies (R4).
```
New:
```
In the limit Breaker's strategy gives the inequalities (L1)--(L3). In Section \ref{B:secrows} we conclude from them that almost every vertex is a row with (R1)--(R3), and that the rows of $x^*$ and of a typical $y$ satisfy (R4).
```

**W14 (Fact 4).** Few common neighbours do not mean none.

Old:
```
so this play does not hit the neighbours of $b$.
```
New:
```
so this play hits only few neighbours of $b$.
```

**W15 (Appendix A, Step 5, the sentence on t=1).** The term can also be zero; and more than one term has the factor.

Old:
```
But the singular term is negative,
```
New:
```
But the terms with the singular factor are never positive,
```

**W16 (proof of Lemma B:bulk).** V is the set of vertices; here the movement is meant.

Old:
```
So $V\le 5n+6C_0nq/\ln^2n$, and both are bulk tests.
```
New:
```
So the movement of both tests is at most $5n+6C_0nq/\ln^2n$, and both are bulk tests.
```

## 6. The items of the two reports

**First report.** E1, E2, E3, E4, E5, E6: done correctly. W1, W2, W4, W6-W15: done. W3: done in part, see W1 above. W5: done in part, see N1 above.

**Second report.** 3.1-3.10: done correctly. 4.1: done, with one new collision (N3) and the names of the balances (N4) left. 4.2: done except for the remark that D^c and H^c are not symmetric (W7). 4.3, 4.4, 4.6-4.10: done. 4.5: done, with one inaccurate word (W6). 5.1-5.4: done correctly. 5.5: taken over, but the proposed text itself has the gap S1. 5.6 (optional): not done; this does not matter, the present proof of (B:QM) is right. 5.7: done where it still applies.
