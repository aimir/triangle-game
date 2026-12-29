# Referee report on the changed version

Numbers are those of the printed paper. All old texts below occur exactly once in the source; with all replacements together the text compiles, has the same number of pages (28) and is about 900 characters longer.

## 1. Verdict

**No serious error.** I compared the two versions, derived every mathematical change again, and then read the whole paper once. All changes are correct. The new proof of Proposition 15, the single cell in the free balance and the factor `1-mu` in Section 14 are real simplifications and lose nothing.

What remains: one wrong symbol, two inaccurate sentences in Section 6.2, one range in (24) that is stated too narrowly, and some points of notation (Section 4). Section 5 has eight short replacements for places where a reader stops.

Not checked: the certified computer step (the table and the text about it did not change; I only tested the conditions (26) and compared the 19 lines with the data file).

## 2. The changes

| Change | Verdict |
|---|---|
| (a) Convention for ordered pairs after Theorem 9 | correct; movement and range do not grow under the average |
| (a) Lemma 10(b) | correct: free side at most half the product of the sizes of `X` and `Y`, left side at least `eta q e(X,Y)/2` |
| (a) Lemma 13 | correct: both sides of (12) are halved; `V_F <= 2n` |
| (a) Lemma 14, hits | correct: count `= Lambda q * 2 sum F_t(e_t)`, then (12) gives the factor `q/n` over ordered pairs |
| (a) Proposition 15 | correct: factor `4 C_1 Lambda q * q/n` gives exactly `c(x,k)+c(k,x)` and `(q/n) sum g c` |
| (b) New proof of Proposition 15 | correct; details below |
| (c) One cell `I` in the free balance: Lemma 14, (F2), Lemma 19(b), (T3) for classes and for `*` | correct; details below |
| (d) (T1) without the part on `H` | correct; that part was never used. The bound `(C_0+1)/R` follows from (14) |
| (d) (T4) with one `j` | correct; details below |
| (e) `bold H = (1-mu)H` and the short proof of (R2) | correct; details below |
| (f) Pairs `xx`, `H^0=1` | consistent |
| (g) Section 2: "for all `0<=t<=x`", stopping a row, "one play for each level" | correct and sufficient for Lemma 4 and Lemma 5 |
| (g) Lemma 11: `+2` in the cost of a service, `t=t*` in (c) | correct; the bound for the size of `W` stays true because `P` has at least `l` elements |
| (g) Step (3), step (6) | correct |
| (g) Appendix A, remark on the new `E_t` | correct; `A_t`, `Delta`, `p`, `f` do not change, and only the listed facts are used later |
| (g) `r_y=infinity`, `r_x=0` after Lemma 13 | correct |
| New names `j_0`, "type", `varrho_t` | done everywhere except in one place (4.1) |
| Sections 1.3, 1.4, 6.2 | see 4.2, 4.9, 4.10; the rest agrees with what is proved |

**Proposition 15.**
- *Threats.* A pair closed in turn `t` is lost `chi_t` times, and the other closings only help. The pairs `xy` with `y in O_t(x)∩N_t(k)` and `ky` with `y in O_t(k)∩N_t(x)` are different unordered pairs. So each threat is counted once, with weight `w_t`, and the first sum in (16) is `c_t(x,k)+c_t(k,x)`.
- *Weights.* By the symmetry of `w_t`, the first two products summed over unordered pairs are the first product summed over ordered pairs. This is `(g_t/n) sum c'_t(x,k)` over ordered `(x,k)`.
- *Errors.* `sum Delta Q^2 <= (C/n) sum u_t^2 <= C q^2/n`, and the third product gives at most `(C_0^2/n) sum u_t^2`. Both are `O(1)` per turn, together `O(nq)`.
- *Movement.* At most `n` from the times `t_x`, `C/ln^2 n` per turn from Lemma 11(b), `Cq/n` per turn from the weights.
- *Lemma 13.* For fixed `x` the factors `1[x in X, t<t_x]` and `1[x in Y]` do not depend on `y`. The condition `t<t_y` is in `r_y`. So `phi_y` is nondecreasing, as required. The error is `(q/n) C_0 q n o(n) = o(n^2)`.
- I also tested the two counting identities and the count of the hits in Lemma 14 by computer on many small random positions. They hold (up to rounding).

**One cell.** In Lemma 14 the clock of `y` plays no role, because `F'=F(1-S)` with the symmetric `S`. In (T3) each claim has its own `j`, the cell of the clock of `y`. The claims with the cells `i',j` have `sum g = |A||K|D^{i'j}(A,K)`. The errors of (18) and Lemma 20 enter per claim with `sum g <= C_0 n^2` (or `C_0 n` for `*`), those of Lemma 17 once for each of the at most `R_1^2` pairs of cells. So `sum_j rho^{i'j} D^{i'j}` appears as claimed.

**(T4).** `D^{<=j}` grows with `j`, and `tau_K^j` does not decrease by (T2). In (23), and in the two formulas for (R4), `l-1` satisfies the condition with `4/R`, so it is at most the `j` of (T4), and the exponential with `l-1` is not smaller. Proof of (T4): the error `omega'_i` does not depend on `j`, the others are summed over all `j`; so `j` may depend on `K`.

**(R2).** `F^t(K) <= (1-mu)F'` because every hit carries the factor `bold H^{i'}(a,K)`. Then `(1-mu)(1+mu) <= 1` and `(1-mu)(1+sigma) >= 1+sigma/2`. The other uses of `bold H` also hold:
- it is nonincreasing in `i`, also from `i=0` to `i=1`;
- it differs from `H` by at most `mu`, which gives `3 C_0 mu` and `3 mu` in the estimates of the threats;
- at `o` it is `1` and nothing is played, so `f(o)=f'(o)=G_t(o)=1` and the means are at least `zeta^2`;
- for `K` in `B_a` everything is `0`, also `bold H^0`;
- rows of level `0` (`j=1` in (R3), `i_0=0`) satisfy (R2) trivially.

**Pairs `xx`.** `H^i(x,x)=0` for `i>=1` is what (17), the hits in (T3) and "`H^i(x,y)=1` implies `y in O_{t_x}(x)`" need. (T4) and (T3) are trivial for `i=0`.

## 3. Serious errors

None.

## 4. Small errors

**4.1 Remark after Lemma 19: a symbol that no longer exists.** The number of types is now `j_0`.
Old:
```latex
which gives an error of order $jn$.
```
New:
```latex
which gives an error of order $j_0n$.
```

**4.2 Section 6.2, "One exceptional vertex": two sentences do not agree with the proof.** The frozen data belong to `s^0`, which is not the last checkpoint before `t*` but in general the one before it. And the remaining extra claims do not only slow down the tests: step (3) keeps the partners close to their frozen rows.
Old:
```latex
They work only for a short time, because they use the rows of the partners as they were at the last checkpoint. Before that, almost all vertices have good rows, and Breaker uses a part of his $\rho q$ extra claims to close all pairs at the few others. The rest of the extra claims keeps the movement of the tests small.
```
New:
```latex
They work only for a short time, because they use the rows of the partners as they were at a recent checkpoint. At this checkpoint almost all vertices have good rows, and Breaker uses a part of his $\rho q$ extra claims to close all pairs at the few others. Other extra claims make sure that most partners were hardly played between the checkpoint and their play with this vertex, and that the tests move slowly.
```

**4.3 Proof of Lemma 13.** `t_y, t'_y, epsilon_y` are left over from the symmetric form of the test. They now belong to `k`.
Old:
```latex
The parameters are the numbers $a_y,r_y,t_y,t'_y,\epsilon_y$ for all $y$.
```
New:
```latex
The parameters are the numbers $a_y,r_y$ for all $y$ and $t_k,t'_k,\epsilon_k$ for all $k$.
```

**4.4 Section 14, before (24).** The last state of a row "up to the cell `i_0`" needs (24) for `i=i_0` even if this cell has no block, so that there is no level "in the cell". The proof gives this, but the sentence does not.
Old:
```latex
We show for every $K\in\Omega$ and every level $t$ in the cell $i$
```
New:
```latex
We show for every $K\in\Omega$, every cell $i$ and every level $t$ up to the end of the blocks of this cell
```

**4.5 `C_1` is defined inside the proof of Proposition 15 but used in the proof of Lemma 19, also for `W^fr`.** Define it with `W_t` and delete the definition in the proof.

Old:
```latex
W_t(x,y)=\exp(\beta_nQ_t(x,y)) .\]
```
New:
```latex
W_t(x,y)=\exp(\beta_nQ_t(x,y))\ \le\ C_1:=\exp(2\beta C_0^2) .\]
```
Old:
```latex
\emph{They cancel.} Let $C_1$ be an upper bound for all $W_t$. Test
```
New:
```latex
\emph{They cancel.} Test
```

**4.6 Section 11: `W` is doubly defined.** In the proof of Lemma 17 `W_{s^0}` is a function at time `s^0`; in Lemma 19(d) `W_{s^0}(x,y)` is a weight.
Old:
```latex
\section{Classes of vertices}\label{B:seccls}
For $W:V^2
```
New:
```latex
\section{Classes of vertices}\label{B:seccls}
In this section $W$ is any function, not the weight $W_t$. For $W:V^2
```

**4.7 Section 6.3.** `K` is a multiplier in Part I and a class in Part II.
Old:
```latex
So $\ell$, $\sigma$, $\gamma$ and $\omega$ have a new meaning here.
```
New:
```latex
So $K$, $\ell$, $\sigma$, $\gamma$ and $\omega$ have a new meaning here.
```

**4.8 (T4).** The range of `j` should be stated.
Old:
```latex
where $j\ge0$ depends on $K$: it is the largest number with $\tau^j_K\le\tau_a^i+\frac5R$.
```
New:
```latex
where $j$ depends on $K$: it is the largest $j\in\{0,\dots,R_1\}$ with $\tau^j_K\le\tau_a^i+\frac5R$.
```

**4.9 Section 6.2, "Statements about most vertices".** Proposition 15 is also the reason for (R4).
Old:
```latex
we get the inequalities behind (R2) and (R3) for large sets
```
New:
```latex
we get the inequalities behind (R2)--(R4) for large sets
```

**4.10 Section 1.4.** "The reports are in the folder `check`" is true only if the reports on the present Sections 6-15 are put there. The two reports that I found with the preceding version speak about an earlier text, and the README there says so.

## 5. Places where a reader will stumble

**5.1 Theorem 9: why are there types?** The idea of the proof does not mention them. Add at its end:
Old:
```latex
$\Phi$ stays bounded.
```
New:
```latex
$\Phi$ stays bounded. (The types are needed for \eqref{B:C2}: in the turns of one type $g_t$ is almost constant. So each type gets its own potential.)
```

**5.2 (10): why the weight `g_t`?** It is the "suitable weight" of Section 6.2, but the reader learns this only from the proof of (12).
Old:
```latex
\frac1{\beta_n(1-S_t(e_t))}\le C_0 .\end{equation}
```
New:
```latex
\frac1{\beta_n(1-S_t(e_t))}\le C_0 .\end{equation}
With the weight $g_t$ the free claims of every turn count $g_tf_t=\frac nq$ together.
```

**5.3 Proposition 15, use of Lemma 13.** The lemma has no factor that depends on `x` and `t`.
Old:
```latex
once for each of the two terms of $\chi_t$. For the first term
```
New:
```latex
once for each of the two terms of $\chi_t$. (The factors $\one[x\in X,\,t<t_x]$ and $\one[x\in Y]$ are the same for all $y$, so they do no harm.) For the first term
```

**5.4 Flags.** `R_x(s)` looks like the constant `R` and is used only once. The meaning of the three numbers is not said.

Old:
```latex
At a checkpoint $s$ let $R_x(s)$ be the maximum of the following numbers, for all $J\in\mathcal P_s$ and all cells $i$:
```
New:
```latex
A vertex $x$ is \emph{flagged} at a checkpoint $s$ if one of the following numbers is larger than $\xi$ for some $J\in\mathcal P_s$ and some cell $i$:
```
Old:
```latex
The vertex $x$ is \emph{flagged} at $s$ if $R_x(s)>\xi$.
```
New:
```latex
So at an unflagged vertex the threats (F1), the free claims and hits (F2) and the open pairs (F3) are not worse than Section \ref{B:secbulk} shows for most vertices.
```

**5.5 Section 12: why freeze?**
Old:
```latex
For the tests we freeze the data of the partners at $s^0$.
```
New:
```latex
The sets $N_t(k)$ and $O_t(k)$ of all partners $k$ together change in every turn, which is too much for a row test. So we freeze them at $s^0$.
```

**5.6 (T3) for `*`: `j` is not explained there.**
Old:
```latex
by $S(x^*,y;i',j)+\frac CR+e_y$; this makes
```
New:
```latex
by $S(x^*,y;i',j)+\frac CR+e_y$, with $j$ as before; this makes
```

**5.7 Section 14: a row needs functions that are constant in a block, but `G_t` is a minimum over all `s<t`.**
Old:
```latex
Then $D_a^t$ is defined by (R1).
```
New:
```latex
(Inside a block $G_t$ is constant: only for $Z=K$ new $s$ enter, and they have $E_s=E_t$.) Then $D_a^t$ is defined by (R1).
```

**5.8 Section 14, after (23).** (T4) now has one fixed `j`, and the letter `j` is taken by the cell of `K`.
Old:
```latex
So we can use (T4) for the row $K$ and its cell $j$ with the cell $l-1$ of $L$.
```
New:
```latex
So $l-1$ is at most the number that (T4), for the row $K$ and its cell $j$, assigns to the class $L$. Hence (T4) is true with $l-1$ in place of this number.
```

**5.9 Section 8, clocks.** Section 6.2 now gives the reason with the level, so this passage repeats it, and "both" is unclear for a clock with three parts. Shorter:
Old:
```latex
Time and level are not good parameters for the row of $x$: the row can be played out while the time hardly changes, and many pairs at $x$ can be closed while its level stands still. The clock moves with both. It starts at $0$
```
New:
```latex
The level alone is not a good parameter (Section \ref{B:secstat}), and the time is not one either: the row can be played out while the time hardly changes. The clock starts at $0$
```

Optional: Lemma 14 is used only for indicator functions. With `X, Y` in place of `u, psi` in the statement, the first sentence of its proof can go.
