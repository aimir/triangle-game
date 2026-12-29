# Referee report B: Sections 11-15 and their fit to Part I

Scope: Sections 11-15 checked line by line, with Sections 7-10 taken as proved. Sections 1-10 and the appendix were read once. Line numbers refer to `sqrt2.tex`.

## 1. Verdict

**No serious error found.** Sections 11-15 are correct, and their output satisfies the definition of a row, (R1)-(R4) and the hypotheses of Theorem 2 exactly. The order of constants works, also after summation over classes and cells.

The remaining points are small: one unclear convention, one index range, a few inaccurate sentences in Sections 1.3, 2.1 and 6.2, and notation clashes. There is one real simplification of Section 14 (the three cases for (R2) become one line, see 6.1) and three smaller ones.

## 2. Statements

| Statement | Verdict | Remarks |
|---|---|---|
| Lemma 16 (Frieze-Kannan) | correct | standard, complete |
| Lemma 17 (a), (b), (c) | correct | needs `nu << eps`, which the order gives |
| (F1)-(F3), Lemma 18 | correct | o(n) flagged vertices, so killing takes o(nq) turns, less than one window |
| Lemma 19 (a) | correct | |
| Lemma 19 (b) | correct | `2 theta q` bad plays and `2 theta` per good play give `C theta n` |
| Lemma 19 (c) | correct | |
| Lemma 19 (d), all `t <= t*` | correct | `t <= s^0` is (F3); later times use frozen weights, then `omega_y` |
| (17), (18), Lemma 20 | correct | `e_y` does not depend on `t`, `i`, `j`, as needed in Section 15 |
| Definition 21 | consistent | (T4) should say `i >= 1`; see 4.2 |
| Prop. 22, (T1), (T2) | correct | |
| Prop. 22, good classes | correct | bad mass `<= 2mu^2+mu^3`, mass of `B_a` `<= mu/2+mu/2` |
| Prop. 22, (T3) for classes | correct | |
| Prop. 22, (T3) for `*` | correct | errors `M R_1 (xi+theta)` are covered by `C_M(xi+theta)` |
| Prop. 22, (T4) | correct | |
| Prop. 23 | correct | the three cases can go, see 6.1 |
| Section 15, Theorem 1 | correct | given Sections 6-10 and Theorem 2 |
| Lemma 7 (read once) | correct | all numerical constants recomputed |

## 3. What was checked in detail

**Order of constants.**
- The target is `mu^4` for the averaged errors.
- `C/R` enters once per claim and not once per cell, so there is no factor `R^2 * 1/R`.
- `C_R eps` is summed over at most `R_1^2` cells and is an average over all of `V`, so no factor `M` appears.
- `xi`, `theta` and `nu` do get factors `M R_1^2`, and they are chosen after `M`.

**The convention for pairs `xx`.** It enters in these places, and all are consistent:
- (17): `k=y` is not in `O_t(y)`, and `H^j(y,y)=0`.
- Hits in (T3): `1[y in O_T(x)] >= H^{i'}(x,y)` would be false for `y=x` without the convention.
- (T4): `H^i(x,y)=1` implies `y in O_{t_x}(x)`, for `i >= 1`.
- (T1), `i=1`: the pair `xx` adds `1/n` to the strip bound, which is harmless.
- (T3), lower bound for `1-H^i`: the pairs `xx` only help.
- For `i=0` we have `H^0(x,x)=1`, although `x` is not in `O_0(x)`. This does no harm, because (T4) is trivial for `i=0`.

**Compatibility.** (T2) has slack `1/R`. Formula (23) and its two copies for (R4) need `4/R`. (T4) offers `5/R`. In the proof of (T4) the class minimum costs one more `1/R`, which gives `6/R`.

**Maxima over `i` and `j` in (T4).** The error `omega'_i` does not depend on `j` and is `C/R` for each single `a` and `i`. All other errors are summed over `i` and `j`.

**Rows.**
- Masses: `K` has mass `(2/beta')m_K` and density `(beta'/2)D`, so lengths of blocks, levels, `r^t` and `F^t` have the right factors.
- The functions are constant inside a block, also `G_t(K)` in the block of `K` itself.
- `(E_t,G_t)` is the last state of the row of `K` up to cell `j-1`, because `G_t <= H^j <= H^{j-1}` in bold letters. `K` is good because it is not in `B_a`. Level 0 occurs and is allowed.
- There is no circularity: all rows are given by formulas, and (R2) for one row uses only (T1)-(T4).
- Using `beta'` in the exponent of (R3) and (R4) goes in the right direction.
- The three cases for (R2) are correct as printed.
- Levels: `(1-t)^2 >= zeta^2` on an interval that starts at 0 gives `t <= 1-zeta`.
- The rows of `*` and `J` come from the same table, and (R4) holds by definition of `f` and `f'`.

**Section 15.**
- `Z` can rise by at most `3/(2q)` per play at an end, so there are at least `delta q/8` plays.
- The claimed pairs are distinct and were open at time `t(y)`.
- The errors are summed over `i, i'`, so the dependence of the cells on `y` is harmless.
- `t(y)` can be long before `s^0`. This is covered, because Lemma 20 and the table hold for all `t <= t*`.
- `2mu < delta rho/160` gives one `y` with both properties, and `1-7delta/8+mu < 1-3delta/4-2/q`.

## 4. Errors

### 4.1 Serious errors

None.

### 4.2 Small errors, with old and new text

1. **Line 370, convention.** It contradicts `H^0=1` as written.
   - Old: `We count the pairs $xx$ as closed from the start, so $D^{ij}_s(x,x)=0$ and $H^i_s(x,x)=0$.`
   - New: `We count the pairs $xx$ as closed, so $D^{ij}_s(x,x)=0$ and $H^i_s(x,x)=0$ for $i\ge1$.`

2. **Line 465, (T4).** The proof does not work for `i=0`, and only `i >= 1` is used.
   - Old: `For $a=*$ and every good class $a$, and for all $i$,`
   - New: `For $a=*$ and every good class $a$, and for all $i\ge1$,`

3. **Line 39, item 4 of Section 1.3.** On the board, "few" is wrong: if `bk` is open, then `k` and `b` have no common neighbour at all.
   - Old: `But then $k$ and $b$ have few common neighbours, as each of them would have closed $bk$. So when Maker played $ak$, few neighbours of $b$ were hit.`
   - New: `But then $k$ and $b$ have no common neighbour, because it would have closed $bk$. So when Maker played $ak$, no neighbour of $b$ was hit. (In densities: if many of the pairs $bk$ are open, then few neighbours of $b$ were hit.)`

4. **Line 65.** `beta > 2` is used a second time in Part II, for `sigma > 0`.
   - Old: `it is the only place where $\beta>2$ is used.`
   - New: `in Part I this is the only place where $\beta>2$ is used.`

5. **Line 193, Section 6.2.** The lemma says nothing about single pairs of classes, as Section 11 itself stresses.
   - Old: `such that the dense graph $\tD$ looks constant between any two of them.`
   - New: `such that, on average over all pairs of classes, the dense graph $\tD$ and the graph of the open pairs look constant between two classes.`

6. **Line 191, Section 6.2.** Nothing is random, and only one direction is proved.
   - Old: `a pair with common neighbours is closed with the probability that Part I predicts.`
   - New: `among the pairs with many common neighbours at most the share that Part I predicts is still open.`

7. **Line 43, Section 1.3.** The densities agree only with weights.
   - Old: `So his claims form a dense graph with the same densities as Maker's sparse graph.`
   - New: `So his claims, with suitable weights, form a dense graph that has the same densities as Maker's sparse graph, up to the scaling.`

8. **Line 180.** This is proved for the rows of Section 14, not for all vertices of the board.
   - Old: `Later all levels turn out to be at most $1-\zeta$, and there $\bar h=h$.`
   - New: `The rows that we construct in Section \ref{B:secrows} turn out to have levels at most $1-\zeta$, and there $\bar h=h$.`

9. **Line 430, remark.** `V_F` of order `n/q` gives `err_F` of order `jn`.
   - Old: `together $n/q$, which gives an error of order $n$.`
   - New: `together $n/q$, which gives an error of order $jn$.`

10. **Line 70.** Rows of level 0 are used in (R3).
    - Old: `A \emph{row} $a$ of level $x\le1$ describes finitely many plays.`
    - New: `A \emph{row} $a$ of level $x\in[0,1]$ describes finitely many plays (none, if $x=0$).`

11. **Line 414, notation.** `mu_t(x,k)` in Lemma 19 clashes with the constant `mu`, which is used in the next section. Write `\varrho_t(x,k)` in the test `F^3` and in the proof of (b).

12. **Line 455, notation.** The class `Z` in `\sum_Z m_Z` clashes with `Z_t(x,y)`.
    - Add after the display: `(Here $Z$ runs over the classes; it has nothing to do with $Z_t(x,y)$.)`

## 5. Places where a reader will stumble

**5.1 Section 6.2 never mentions the clocks.** This is the gap that hurts most: the table, its double index and the compatibility of cells are incomprehensible without them. Add after the paragraph "Classes":

> `\emph{Clocks.} A row of Part I is followed along its level. On the board the level is not a good parameter, because many pairs at $x$ can be closed while $x$ is not played. So each vertex gets a clock that moves with the time, with its level and with the number of closed pairs. We divide the clocks into short cells. In one cell little happens at the vertex, so its row is described by finitely many states.`

**5.2 Section 6.2 does not say why Breaker must know the classes.** Replace `The classes are the kinds of Part I. Breaker knows them: he computes them again and again from the position on the board.` by

> `The classes are the kinds of Part I. Breaker computes them again and again from the position on the board. He needs this for the single vertices below: there he can afford only few tests, so he cannot test all sets of vertices, but he can test the boundedly many classes if he knows them in advance.`

**5.3 Section 6.2, "One exceptional vertex", leaves out the killing.** Replace `So there are extra tests for each single vertex, and Breaker uses a small part $\rho q$ of his claims for repairs which keep these tests under control.` by

> `So there are extra tests for each single vertex. They work only for a short time, because they use the rows of the partners as they were at the last checkpoints. Before that, almost all vertices have good rows, and Breaker uses a part of his $\rho q$ extra claims to close all pairs at the few others. The rest of the extra claims keeps the movement of the tests small.`

**5.4 Section 6.2, "The end", should admit that something is left out.** Replace `It satisfies the conditions (R1)--(R4) up to small errors.` by

> `It satisfies the conditions (R1)--(R4) up to small errors, except for a few classes that we leave out.`

**5.5 Definition 21: why `j-1` in `U` but `j` in `S`, and why `H^i` at the end of the cell?** Add before the definition:

> `Read $D^{ij}(a,K)$ as the plays of $a$ with partners in $K$, made while the clock of $a$ was in the cell $i$ and that of the partner in the cell $j$. At such a play the partner surely had the neighbours $D^{\le j-1}(K,\cdot)$, and what is counted in $H^i(a,\cdot)$ was surely still open. We always take the value that is on the safe side; the difference is of order $\frac1R$ by (T1).`

**5.6 (T4): the condition on `j` looks arbitrary.** Add after the definition:

> `In (T4) the condition on $j$ says that the state $j$ of $K$ is not later than the state $i$ of $a$, up to $\frac5R$. As $D^{\le j}$ grows with $j$, the maximum is attained at the largest such $j$.`

**5.7 Proof of Proposition 22: four similar arguments on two pages.** A small overview at the start would help:

| | classes | `*`, before `s^0` | `*`, from `s^0` on |
|---|---|---|---|
| free claims | Lemma 14 | (F2) | Lemma 19(b) |
| hits | Lemma 14 | (F2) | Lemma 19(c) |
| `S_T` | (18) | Lemma 20 | Lemma 20 |
| (T4) | Prop. 15 | (F3) | Lemma 19(d) |

**5.8 Section 12: why (d) for all `t`?** Add after the lemma:

> `Part (d) is needed for all $t\le t^*$ and not only at the end, because (T4) speaks about all cells of $*$, also about those that were passed long before $s^0$.`

**5.9 Section 14, line 516.** Old: `Then $K$ is good.` New: `Then $K$ is good, because $K\notin B_a$.`

**5.10 Section 15, line 555.** Why is the value at least `Z_{t+1}`? Add: `(at step (4) Maker's graph is already that of time $t+1$, and later claims in the turn only remove open pairs)`.

**5.11 Superfluous.**
- The second cell `I'` in the free balance (6.2).
- The `H` part of (T1) (6.3).
- General functions `u, psi` in Lemma 14; only indicators are used.
- `5/R` in (T4); `4/R` is enough.

With the changes in 4.2 and 5.1-5.4, Sections 1.3 and 6.2 are accurate descriptions of the proof.

## 6. Simplifications

**6.1 (R2) without the three cases.** Lower `H` by a factor instead of a summand. Drop `mu'` and put, for `K` not in `B_a`,

`\mathbf H^i(a,K)=(1-\mu)H^i(a,K).`

*Proof of (R2).*
- As before `r^t(K) <= (1+sigma/2) r'`. Now also `F^t(K) <= (1-mu)F'`, because the hits contain the factor `\mathbf H^{i'}(a,K)`.
- (T3) says `H^i(a,K) <= 1+mu-(1+sigma)(r'+F')`. Multiply by `1-mu`.
- `(1-mu)(1+mu) <= 1`, and `(1-mu)(1+sigma) >= 1+sigma/2` if `mu <= sigma/(2+2sigma)`.
- So `\mathbf H^i(a,K) <= 1-(1+sigma/2)r'-(1-mu)F' <= 1-r^t(K)-F^t(K)`. Done.

All other uses of bold `H` remain true. It is nonincreasing in `i`, at most `H`, and differs from `H` by at most `mu`. In the estimates of the threats `mu'` becomes `mu`, so `mu'+2mu` becomes `3mu` in both places.

**6.2 One cell in the free balance.** Define `\Delta^{free}_x(\psi;I)` without the condition `c^y in I'`.
- In (T3) `S_T(x,y)` is replaced claim by claim by `S(x,y;i',j)`, where `j` is the cell of the clock of `y` at this claim. The errors are summed over `j` anyway. So the sum over `j` appears by itself, exactly as the proof already does for `*` after `s^0` with Lemma 19(b).
- Lemma 14, (F2) and the proof of (T3) become shorter, and (F2) gets the same form as Lemma 19(b).

**6.3 Delete the second inequality in (T1)**, the one for `H^{i-1}-H^i`. It is never used. Proposition 23 needs from (T1) only the bound `C_0`, the monotonicity of `H`, and the inequality for `D`. Formula (17) uses the strip bound directly.

**6.4 (T4) with one `j`.** By monotonicity the maximum over `j` can be replaced by the largest `j` with `\tau_K^j <= \tau_a^i+5/R`. The statement becomes easier to read. In the proof the errors are still summed over `j`.

I looked for a way to avoid the tests for single vertices (Section 12) and found none. The row of `x^*` can be played out in `q` turns, and both halves of (R4) are used in Part I, because the multiplier `gamma` is positive for both rows in most lines of the table.
