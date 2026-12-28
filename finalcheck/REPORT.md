# Final check of paper/sqrt2.tex

sha256 of the version checked in the first round (sections A to E): `8740eeda73d085f851372cf837b9b2a3c9dafcdc2209614757290cbfe8f9e848`

sha256 of the version checked in the second round (last section): `98a83bfa4a007b9c2547704823e385daf0c02d9cf9875209e1c4c48e47a8bacf`

Read: the text itself and the diff to the version of the last referee. No README, notes or report. Labels: CORRECT / WRONG / GAP / UNCLEAR.
Weights: *serious* (touches the proof), *small* (one line repairs it), *nit* (wording only).

## Verdict
Part II and the deduction of Theorem 1 are proved as they stand (given the statement of Theorem A:main). No serious and no small error was found in the changed passages, in the older repairs, or in the rest of Part II. What is left are nits, all listed in section D. Not covered by this verdict: the proofs of Part I and its certificate (see E).

| item | verdict |
|---|---|
| A1 cut-off at +-1, "no circle", F_t=0 from t* on | CORRECT (nits D1, D2) |
| A2 last turn excluded | CORRECT (nit D3) |
| A3 new proof for Delta^B | CORRECT |
| A4 phi_1=1, alpha_1=1, averages of chi | CORRECT |
| A5 present value S in step (4) | CORRECT |
| A6 introduction: lower bound, Theorem 1 | CORRECT; content of [LNR] not checked |
| A6 introduction: status paragraph | UNCLEAR (nit D4: "three programs" / "the two programs") |
| other changed passages | CORRECT (nits D5, D6) |
| B1 index l=1 in (m3) | CORRECT |
| B2 fact (iv) with Borel G_n | CORRECT |
| B3 "l != k" in Prop. comp | CORRECT |
| B4 Y*_n and d_n | CORRECT |
| B5 stopping rule of step (6) | CORRECT |
| B6 joint choice of the sequences | CORRECT |
| B7 "errors do not add up" | CORRECT |
| C Part II as a whole | CORRECT (nits D6, D7) |

## A. Changed passages

### A1. Cut-off, "there is no circle" — CORRECT

**The family.** Fixed before the game, each with its negative:
1. Lemma sets(a): 1[x in e], n tests.
2. Lemma sets(b): one test for each (X,Y), weight n^{-|X|-|Y|-3}/4.
3. Lemma rep: parameters x, sigma_k, t_k, t'_k, Y and three times per y: n^{O(n)} tests.
4. Lemma bulk: F, F'=F(1-S) and the threat test; parameters X, Y, cells, s: 4^n n^C tests.
5. Lemma last: F^1,...,F^4 for each checkpoint, x, y or (p,z,I): at most n^{r_n+C} r_n^{r_n} tests.

Only the threat test, F^3 and F^4 can leave [-1,1] in an arbitrary history. The map v -> max(-1,min(1,v)) is odd and 1-Lipschitz. So -F stays in the family, number and weights do not change, a cut test is still determined by the history before turn t, and its movement is not larger.

**Order of the argument** (every line uses only lines above it):
1. *Theorem cal.* Its proof uses only |F|<=1, f_t<=q, g_t<=C_0 (true for t<t*) and "every pair open after the turn has G_t>=v". The number of the other claims plays no role, nor does it matter whether step (6) fits the budget. So (C1), (C2) hold after every turn t<t* in every history, with A_F and V_F summed **up to the present turn** (the weights lambda_F carry the values so far). This is what the proof gives and what the text needs. The version with the final values is weaker and would need an extra argument inside the induction.
2. *Lemma sets(a).* Turns: (n^2/2)/(eta q/2) = nq/(eta beta_n), half of T_0 nq. (C1) for 1[x in e]: due <= n+(24/j)(n+due)+o(n), so due<=1.1n, |N|<=2.2n/(eta q)<Lambda q. No bound for another test is used, only |F|<=1. A_F<=3n for row tests needs |F|<=1 only, which the cut-off gives for every history.
3. *Lemma sets(b).* (C1) gives due<=(1+100/j)|X||Y|/2+2j^2q(|X|+|Y|+4)ln n; the factor 2 leaves room for the additive 2jq from the jump at t*. The left side is >= (eta q/4)e(X,Y).
4. *Lemma load,* induction on the turn. Given (a) for the turns <t: loads at the start of step (6) of turn t are <=2l+q/ln^2 n+1+(1+rho)q<=3q. Sets(b) for Maker's graph *with* e_t: Theta|K|<=(15/eta)|K|+(|K|+|P|)ln^2 n, so |K|<=2|P|/ln^3 n and the step costs <=2Gamma/ln^3 n=rho q/8. Then |P_t(x)|<=2l by the backward sum (recomputed: alpha_i, M_i, 640l/(rho ln^3 n)<=l/2 are right). Then (b), (c).
5. *Cut-off inactive before t*.* From 2: threat test <=(|N(k)|+|N(x)|)/(2 Lambda q)<=1; 0<=S^fr<=2Lambda, so |1-S^fr|<=1+2Lambda; F^4<=|N_{s0}(k)|/(Lambda q)<=1. F' lies in [0,1] since S<1-eta/2 on open pairs.
6. *V_F.* Lemma rep: <=2n, needs nothing. F,F': <=5n+6T_0nq/ln^2 n from load(b). Threat test: <=2n+1+C nq/ln^2 n+2n/(Lambda q) from load(b). Row tests: <=C+n Theta/(l q)<=n^{0.42} from load(c) and |N(x)|<=Lambda q.
7. Lemmas rep, bulk, fast (uses only step (3)), flag, last follow.

**Step (6) inside the same turn.** Sets(b) is needed after step (5) of turn t for N_{t+1}. This is legitimate for two reasons, each sufficient. (i) After turn t-1 the bound holds, and e_t raises e(K,P) by at most 2, which the slack absorbs. (ii) For the tests of sets(b) all terms of (C1) for turn t are fixed after step (2), and (C1) holds for every continuation of the turn.

**The jump at t*.** "t>=t*" is decided by the history before turn t, so F_t=0 from t* on is a legitimate test. It costs |F_{t*}-F_{t*-1}|<=1, so V_F grows by at most 1 and err_F by at most 2jq=o(n). The potential argument needs only rho_F<=2, so it survives (indeed G_{t*}=0, m_{t*}=0).

**Linearity in Lemma bulk** is linearity of the balances, not of the tests. The tests are built for u=1_X, psi=1_Y only, and general u, psi come from level sets. Lemma last puts psi into the test directly, and its (b), (c) are statements about the uncut quantities, because the cut-off is inactive. The averages over z used later are averages of these inequalities. The cut-off touches neither.

### A2. Last turn excluded — CORRECT
If at most f_t open pairs are left, m_{t+1} does not exist and the number of free claims is not f_t; the exclusion is right. If the critical time exists, an open pair exists at t*, so no turn before t* is of this kind and nothing is lost in Sections bulk to conclusion. If it does not exist, only feasibility of the strategy is needed; the bounds in sets(a) have a factor 2 of room for one more turn. After the last turn there is no open pair, so Maker has no move. (See nit D3 for a turn whose *other* claims close the board.)

### A3. Delta^B — CORRECT
First terms: both sides are (1/n) sum of u(x)psi(y) over ordered (x,y) with xy closed before s by a play at y and c^y(xy) in I'.
Second terms: sum_x u(x) sum_y psi(y) sum_{k: yk free, c^y(yk) in I'} g(yk) tD_T(k,x) 1[x in O_T(y)]
= sum_y psi(y) sum_k g(yk) sum_{x in O_T(y)} tD_T(k,x)u(x), with T the turn of yk. This is the second term of Delta^A_y(u;I').
Same factor beta_n/n^2, same clock (that of the played vertex), same T, same cut "turns <s". Renaming gives the printed identity. Lemma bulk for Delta^A holds for all pairs of functions, so exchanging u and psi is allowed and no new test is needed. The identity was also checked with exact fractions in 48 random small games: always equal (27 of them with nonzero value).
The Delta^A claim itself: number of pairs = sum 2 Lambda q F_t(e_t); (C2) costs Lambda q (q/n) o(n^2)=o(n^2); Lemma rep costs n(q/n)C_0 q eps_n n; the factor (1/n)(q/n)(q/n)=beta_n/n^2 is right. The cell I' in the threat test is no longer needed, but harmless.

### A4. phi_1=1, alpha_1=1, averages of chi — CORRECT
- One more function changes neither density nor closure under exchange (1 is symmetric). Values are in [0,1]. 1-alpha_1=0 may be in the list or not: psi=0 gives balance 0.
- The other kernels are in [0,1]: tD/C_0<=1, min(tau,s/nq)/(2T_0)<=1/2 up to rounding, c/T_1<=1.
- (psi): the factors h>m are (1/n)sum_z 1=1, the coefficients chi_1...chi_m are in [0,1], so "not flagged" gives Delta(psi_n)>=-xi_n. It needs r_n>=m and r_n>=i_h: "n large".
- With step kernels, the integral of alpha_n(z,y)chi(z) dz equals (1/n)sum_z alpha(z,y)*(average of chi over the interval of z) exactly. So the added sentence is what (psi) and fact (ii) need.
- T is not changed (alpha_1 gives constants). phi_1=1 also makes the linear span of the phi_i dense in C(K), as used in (iv).

### A5. Present value S in step (4) — CORRECT
Let O' be the open pairs after steps (1)-(3); O_{t+1} is contained in O', and O' in O_t.
- x*y* is open at t*, so it is open at step (4) of every turn t in [t_1,t*) in which x* is played. Its value is >=S_{t+1}(x*,y*)>=1-3eta/4, because N_{t+1} is used in both and t+1>t_1. It is not claimed, so the full number of other pairs x*y is claimed, all with value >=1-3eta/4.
- For such y, e_t=x*b with b != y, so N_{t+1}(y)=N_t(y) and N_{t+1}(x*) has one element more. Hence S_t(x*,y)>=value-1/q, and x*y was open at the start of turn t. This is what Lemma Sup needs.
- |Y*|>=(eta q/8)(rho q/20)=eta rho q^2/160. The pairs claimed at a and at b are disjoint, so the order v=a,b does not matter.

### A6. Introduction
**Lower bound, Maker first — CORRECT.** Star at a, d leaves, Breaker has made at most dq claims. All d(d-1)/2 pairs of leaves are claimed (else Maker wins). Each other claim spoils at most one outside vertex (joined to a or to a leaf). A clean vertex exists if n-1>d+dq-d(d-1)/2. The right side grows up to d=q+1, where it is (q+1)(q+2)/2. A clean (q+2)-nd leaf creates q+1 threats. So Maker wins if 2n>=q^2+3q+6. Now q<sqrt(2n-2)-3/2 means q^2+3q<2n-17/4, and as q^2+3q is even, q^2+3q<=2n-6: the same condition (also compared by machine for n<=20000). If Breaker moves first the same count gives 2n>=q^2+5q+6, equivalent to q<sqrt(2n+2)-5/2. So both forms fit together.
**Upper bound 2 sqrt n, Maker first — CORRECT.** Answer uv with floor(q/2) claims at u and at v, threats first. Then degrees stay below sqrt n and all threats are claimed, also if q=floor(2 sqrt n).
**Theorem 1 — CORRECT.** sqrt(beta)+eps/2<=sqrt2+eps; Theorem A:main gives (H_beta) with eta=eta(zeta), which depends on beta only, and includes all pairs a != b. The two descriptions of the group model agree. Lower bound: sqrt(2n-2)-3/2=(sqrt2-o(1))sqrt n.
**Description of the two parts — CORRECT.** "on average over each row" is Lemma dense; "almost every pair" is Lemma eqbulk; "on average over partners of the same kind" is Lemma eqmark.
**Status — UNCLEAR, nit D4.** Statements about who refereed what, and about [LNR], cannot be checked from the text.

### Other changed passages — CORRECT
- "extremely large": right; 24/j must be small, so ln ln n of a few hundred.
- "After passing to a further subsequence tau_x converges for almost every x": right and needed (L^1 convergence for each rational b, diagonal sequence, then uniform in b by the bound b'-b+1/nq).
- Paragraph after Theorem A:main: right, except the reference in nit D5.

## B. Older repairs

**B1, l=1 — CORRECT.** For l>=2, c^k(kx*)<=a_{l-1}<c^k(yk) forces the claim kx* before turn T. For l=1 only tD>=0 is used. This is needed: a_0=0 cannot be moved, and in a star at x* all partners have clock near 0, so D*_k may charge the line c''=0. Dropping the claims with c^y(yk)=0 lowers the right side only. For 0<i<N the lines are null for the integral of P*_y, so the weak limits exist; for i=N the set is all of K. In the refinement, for c''>0 the index l is finally >1, a_i decreases to c' (right-continuity of P*_y([0,T_1]x[0,.])), a_{l-1} increases to c'' and gives D*_k([0,T_1]x[0,c'')). The exceptional lines are null for D_yk for almost every y (limprop(a) for the rows k and y). Bounded convergence gives (m3).

**B2, (iv) — CORRECT.** |sum of (G_n-G) against mu^n| <= mass * integral of sup_K|G_n-G| -> 0; then approximation of G in L^1(C(K)) by finite sums h_m phi_{i_m} and (i). Continuity of G_n is not needed. It is used with step functions of the clocks in limprop(b), eqbulk(E),(A), Gamma*_y and (m1),(m2). In each case sup_K|G_n-G|->0 in L^1 follows from (ii)/(iii) on a grid and the strip bound. The one-variable version needs only weak convergence, because h_m is in L^1.

**B3, l != k — CORRECT.** The loss of H_kl is <=beta Delta D_kl+beta Delta Q_kl. (Qm) controls Q_kl only for k != l, since the sampling lemma excludes the diagonal, so l=k must be left out. Nothing is lost: the lower bound for S^m_ik uses H_kl with l not in {0,i,k}.

**B4, Y*_n, d_n — CORRECT.** For almost every fixed y, along the n with y in Y*_n: tau^n(c)=tau^n_y(c')=t(y)/nq, uniform convergence, c<=e_*+o(1), c'<=c_y(t*)->e_y. So limit points lie in Gamma*_y, d_n(y)->0, hence in measure. sup_K|S*_n-S*| and e_n are small off o(n) vertices. The contradiction 1-3eta/4-o(1)<=(1-eta)/theta+o(1) holds on a set of positive measure.

**B5, stopping rule — CORRECT.** The proof needs that the served set is a prefix of the order by load: then every served load is >= the load of every vertex not served, in particular >= max over X_i >= alpha_i. If some vertex with load >=l is not served, the served sum is >Gamma-3q>=Gamma/2. Skipping would destroy the first property. Single loads are <=3q<Gamma, so at least one vertex is served.

**B6, sequences — CORRECT.** The conditions are (1+3r^r(T_1r+2)^2) eps_n r^3 <= (rho beta'/20) r^{-8}, r(eps_n+1/j+C/ln ln n)->0, r<=ln n, r^8<=ln n, r a power of 2. eps_n does not depend on r_n, so each has the form "r_n <= a given function that tends to infinity", and all hold together. r_n theta_n=1/r_n and r_n sigma_n=r_n^{-5/3} tend to 0. r_n^2 xi_n=1/r_n is what (m1) needs.

**B7 — CORRECT.** Steps <=(m+1)T_1 m^{1/4}, plays <=C m^{13/4}. In (Um) every error has the factor Delta_h and sum Delta_h<=C_0. The constant C_1=C_3 in (ind) does not grow with r, because (Qm) comes from the sampling lemma at each lambda separately.

## C. Part II read from start to end
Recomputed: the constants C_0, T_0, Lambda, T_1; all constants in the potential argument (8c<=1/5, 16+2.4<23, 18.4c-0.7<0) and the passage to (C2); the budget of steps (3)-(5); clocks and strip bound; Lemmas sets, load, fast, rep, bulk, flag, last; facts (i)-(iv); limprop, eqbulk, Sup, the sigma-algebra, eqmark; the common path, (QM), sampling, the induction of Prop. comp with the gain beta theta(theta-1), the corollary and the conclusion. Each statement is used in the form in which it now stands. Also the extreme case t*=o(nq) (pure star at x*) is covered: sigma*=0, e_y=0 for almost all y, J_*={0}.
The file compiles (27 pages), no undefined or double label. All references point to the right place except D5.

## D. Remaining points (all nits; none touches the proof)
- **D1.** Section Calibration, definition of V_F, A_F: it is not said that the sums run over the turns so far (V_F includes the step from F_t to F_{t+1} of the last one). *Add:* "At a given time both sums are over the turns so far."
- **D2.** Paragraph "Use": the tests of Lemma sets have V_F=0 only up to t*-1; with F_t=0 from t* on, V_F<=1. The one of (b) is half a sum of two indicators, not an indicator. *Add:* "The jump to 0 at t* adds at most 1 to V_F, that is 2jq=o(n) to err_F."
- **D3.** Theorem cal: if the *other* claims of turn t close the last open pairs, m_{t+1} is not defined although the turn is not excluded. No consequence. *Add if wanted:* then Phi_{t+1}<=1+qv<=1+c Phi_t<=2.
- **D4.** Status: "three programs", but "Files" lists "the two programs" and Part I describes two verifiers. *Name the third or write two.* The paragraph should also say that the repairs made after the last full referee report were checked separately.
- **D5.** Paragraph after Theorem A:main: "see the end of this text" now points to the end of Part II. *Write:* "see the end of Part I". Likewise in "Second verifier": "all proofs of this text" means Part I. "Second program" is used there for two different programs (item (i) of the tests, and the second verifier).
- **D6.** Section Statement, "Method": "In the limit every pair closes at least as fast" - the introduction now rightly says "almost every pair". *Add "almost".*
- **D7.** Proof of Lemma eqmark, before (m1): "all phi=phi_i", but in (m2), (m3) phi depends on one clock. *Add:* "in (m2), (m3) phi is a continuous function >=0 of one clock, for instance phi_i(.,0), phi_i(0,.)".
- Typography: two overfull lines (threat sum in Lemma bulk, definition of the common path).

## E. Not checked
- The proofs of Part I beyond the changed paragraph, the certificate and the programs (nothing was run). Theorem A:main was taken as given.
- The cited papers were not opened: the wording and the content of [LNR], [BS], [GS], and which player moves first in [CE]. The two bounds of [CE] were derived again.
- The statements in the status paragraph about earlier referee work.

## Second round

Checked version: sha256 `98a83bfa4a007b9c2547704823e385daf0c02d9cf9875209e1c4c48e47a8bacf`. Subject: the edits made in answer to D1-D7 and the two overfull lines.

**The diff is complete.** Taking it back from the new text gives exactly the version of the first round (same sha256). It contains the edits below and nothing else.

**Overall verdict: the new text is proved as it stands**, with the same limits as in the first round (Theorem A:main taken as given; section E still applies). No edit breaks anything. Three points of wording remain, R1-R3; none touches the proof.

| edit | verdict |
|---|---|
| D1 "both sums run over the turns so far" | CORRECT |
| D2 values in [0,1], no movement before t*, the jump at t* | CORRECT |
| D3 other claims that close the last open pairs | CORRECT |
| D4 "the three programs" | CORRECT as a count; R1 |
| D4 "the repairs were checked separately" | too broad: R2 |
| D5 "separate verifier", section reference, "test program", "group model part" | CORRECT |
| D6 "almost every pair", marked vertex on average | CORRECT |
| D7 (m2), (m3) for all continuous phi of one clock | CORRECT; R3 |
| threat test with [x <-> k] | CORRECT |
| display for the common path | CORRECT |

**D1.** At the start of turn t the sums run over the turns 0,...,t-1. The last term of V_F compares F_t with F_{t-1}; F_t is fixed by the history before turn t, so the sum is known at that time. These are the values that the proof carries in lambda_F, and the values that the induction of Lemma load needs. A_F<=n^2 and A_F<=3n hold at every time.

**D2.**
- The test of Lemma sets(a) is an indicator. The one of (b) is half a sum of two products of indicators, so its values are 0, 1/2, 1. Neither depends on t before t*, so neither moves.
- At time t the sum V_F contains the comparisons up to (F_{t-1},F_t). For t<=t*-1 the value F_{t*} does not occur, so nothing changes. At time t* the last term is max|0-F_{t*-1}|<=1. From t* on all terms are 0. So the convention adds at most 1 to V_F, for every test.
- err_F contains V_F only in 2jqV_F, so it changes by at most 2jq. A_F does not change: the turns before t* do not see F_{t*}, the later ones contribute 0.
- It is absorbed everywhere. Bulk: 2jq is far below n^2/j. Row: 2jq=o(n), and V_F<=n^{0.42} has room for 1. Lemma sets(b): ln(2/w)=(|X|+|Y|+3)ln n+ln 8, and the text writes |X|+|Y|+4, which leaves j^2 q ln n for j^2 q ln 8+2jq.
- The words "V_F=0" in the proof of Lemma sets are therefore right up to t*-1. At t* one uses either the extra 2jq or the statement at t*-1 and one more play; both fit.

**D3.** Let u be such a turn. More than f_u pairs were open after the threats, so all f_u free claims were made; only m_{u+1} is missing. The text is right that the start of turn u is enough:
- *If the critical time exists,* some pair is open at t*, so no turn before t* is of this kind. All sections from the bulk statements to the conclusion are about such games.
- *If it does not exist,* t*=u+1 is the end, and only two things are needed: every pair has S<1-eta/2 (the definition of t*), and the strategy fits the budget in turn u.
- *Lemma sets(a) at t*=u+1.* Number of turns: the bound counts free claims and does not use the calibration theorem; it has a factor 2 of room. Degrees: 2.2n/(eta q) at the start of turn u, plus one play, <=Lambda q. Clocks: then <=T_1. Row tests: turn u adds at most 2q to A_F, still <=3n.
- *Feasibility of turn u.* Steps (1)-(5) need no estimate. Step (6) needs Lemma sets(b) for Maker's graph with e_u. The bound at the start of turn u and "e_u raises e(X,Y) by at most 2" give it, because the proof of (b) yields a constant near 2 in place of 5 and O(j^2 ln n) in place of ln^2 n. The induction of Lemma load uses the turns <=u only. Its parts (b), (c) say nothing about pairs after turn u, since none is open.
- So no statement at time u+1 needs (C1) at time u+1. (It would hold anyway: Phi_{u+1}<=1+c Phi_u<=2.)

**D5.** The new label exists, the reference prints as Section 10, and that section describes the verifier with outward rounding. The words "second program" and "end of this text" no longer occur.

**D6.** Agrees with Lemma eqbulk (almost every pair) and Lemma eqmark (conditional expectation, that is the average over partners of the same kind), and with the introduction.

**D7.** The printed proof gives the new claim.
- *(m2)*: phi is used only through "minimum of phi on the cell, then add" (needs phi>=0 and the modulus of continuity; errors r_n xi_n and r_n eps'_n) and through fact (iv) with G=psi(y)phi(c), which is a continuous function on K for every continuous phi. No property of the phi_i is used.
- *(m3)*: phi is used through the minimum on [a_{i-1},a_i], its convergence to phi(c') under refinement, and fact (iv) for the left side. Again every continuous phi>=0 works.
- *(m1)* is proved for all continuous phi>=0 on K, so in particular for all phi_i.
- Values in [0,1] are no loss: scaling gives all continuous phi>=0, hence the inequalities (A*), (B*) of measures for all Borel sets.

**Threat test.** [x <-> k] stands for 1_X(k) 1[c_k(t) in I] |N_t(x) n O_t(k) n Y_{I'}(t)|, the factor 1[t<s] stands outside the bracket for both terms, as before. It is explained directly after the display and cannot be mixed up with the indicator, which is written with the symbol 1. The rest of the paragraph is unchanged and still fits (2 Lambda q F_t(e_t) counts both ends).

**Common path.** Only the explanation of c_i, c_k moved from the display into the next line. The first line of the display writes c_i(lambda), c_k(lambda) in full, so all four definitions are as before.

**Compilation.** 27 pages, no overfull line, no undefined or double label.

### Remaining wording
- **R1 (nit).** The third program exists at the place named, but the text says nothing about it: the status paragraph refers to Section 8 and the end of Part I, and these describe only the other two. *Repair:* one sentence in "Numbers of the check": what the third program checks, with which arithmetic, and its result. Not opened and not run here, so its independence and its result are not confirmed by this report.
- **R2 (nit, but a statement of fact).** "The repairs were checked separately by one more agent" says more than was done. This check covered the changes made after the last full referee report, the seven earlier repairs listed under B, and a reading of Part II. It did not cover repairs in the proofs of Part I or the certificate, if there were any. *Repair:* "The later repairs, in the introduction and in Part II, were checked by one more agent; the proofs of Part I were not part of that check." To be exact one may add that the last wording changes follow proposals of the same agent.
- **R3 (nit).** Lemma eqmark, end of the reduction: "for almost every y and all phi_i". For (m2), (m3) the functions are now all continuous phi of one clock, and the exceptional set of y depends on phi. *Repair:* "for almost every y and all phi_i, in (m2), (m3) all phi in a countable dense set". By density and bounded mass this gives (A*), (B*) for almost every y.

## Note by the editor of the paper (not by the referee)

After the second round only the three wording points R1 to R3 were changed, in the way proposed there: one sentence on what the third program checks (status paragraph), the exact scope of this check (status paragraph), and "all phi in a countable dense set" for (m2), (m3) in the proof of Lemma eqmark. No other line of paper/sqrt2.tex was changed.
sha256 of the published version: `a97d0ab5fa58f3cf69b9974d86504862e82471135f1f0c48d45e697a0e3dab6c`
