# Late and coarse information costs nothing: notes

GOAL. A full-information model Q_beta with credit in the budget, and a theorem: Breaker wins Q_{beta0} => (H^c)_beta (credit/credit.tex) for beta > beta0.

## Plan (written first, HEURISTIC until marked otherwise)
1. Q as a game that starts with ONE type of mass 1; Maker may split types at any time (this removes "finite set of types, all masses" and makes one rule out of many).
2. Scaling beta0 -> beta: Breaker books Maker's plays (1+kappa) times too large. Gives margin S <= 1/(1+kappa) and extra budget.
3. Windows of length Delta; labels = rounded record of loads towards the classes of the window before. Q is run on classes with their real masses.
4. Fast cells: row claims at the named centre, partner class known.
5. Difficulty found at once (d): hidden structure inside a pair of classes. Maker plays a x b by a structure (graph) that no bounded partition sees, and later splits b along N(i0). In Q without anything else Breaker would see this at the time of the play. Way out: allow in Q that Maker "rewires" when he splits (new densities with the same loads towards old classes), or prove that rewiring does not help Maker (random structures, compactness).
6. Difficulty (B-bound): at most B row claims per step; with wildly different masses the claims of a class cannot be distributed. The proof of the transfer theorem uses only equal masses and equal steps (credit.tex, Remark (2)), so (H^c) is needed only there.

## Insights so far (HEURISTIC, to be proved in fullinfo.tex)
A. LINEARITY / AVERAGING: **FALSE AS FIRST STATED, CORRECTED.** The first version said: for fixed (d,r) the F from which Breaker wins form a convex set, so Breaker may play the average of several virtual games and types with equal loads may be merged. Wrong, because S <= 1 is required only at OPEN pairs and "open" is not linear in F.
   Counterexample (same d): u has level .9 over a small set L, k has level .9 over a small set J. Position 1: F_uk=0, F_Ju=F_Lk=1, so S_uk=1.8, allowed since uk is closed. Position 2: F_uk=1, F_Ju=F_Lk=1/2, S_uk=.9. If L, J, the class of k are small and everything else at u and k is closed, both can be safe. The average has F_uk=1/2>0 and S_uk=1.35: Maker wins at once.
   Still true: averaging is fine if S <= 1 and the budget inequality hold in both positions at every pair that is open in at least one of them. Lowering F is always harmless.
   Consequence: merging types needs F-rows that agree up to a small error (rounding), or the condition carried along; insight E below is not proved. Nothing in fullinfo.tex may use averaging or merging.
B. MARGIN TRICK. beta=(1+k)^2 beta0. Virtual game: steps h'=(1+k)h, paid threats t'=t/(1+k), r'=(k+r)/(1+k). Then S'=(1+k)S (so S<=1/(1+k)), virtual paid mass P'=P/(1+k), C'=C/(1+k), virtual budget = real budget/(1+k), and r' >= k/(1+k) > 0 always. So "finished" cells and pairs with r=0 make no trouble, and tau only matters for classes of tiny mass.
C. SLOW CELLS / MARTINGALE. Virtual game online on the level of the (late) classes, every class loaded uniformly. Real load of a cell minus virtual load of its class = sum over windows of terms with mean 0 over the class (classes are refined by the loads of each window) and size <= chi. So the deviation is small except for a set of cells of mass exp(-c/chi) (Azuma). No accumulation of errors.
D. BAD CELLS have tiny mass; a partner closes all its pairs to them at tiny cost, paid from the margin.
E. (WITHDRAWN, used A) FAST CELLS become types of their own when they become fast (row claims name them); at the end of the window they are merged by A into finitely many classes. The merge is not justified, see A.
F. SCHEDULING with equal masses and equal steps: a claim on a class pair (a,b) is distributed over the cells of a in turn; the deviation of each cell from its target is one portion, O(1/q) -> 0. No debt.
G. REWIRING is needed (blocks: Maker plays x_s x k_s, s=1..M, with M >> number of labels, and later treats the odd k_s differently). Q must allow: when Maker refines the types he may choose new densities with the same loads towards the old types.

## Change of plan (after a long analysis; reasons, all HEURISTIC)
Obstacles for a theorem "arbitrary rule for arbitrary claims on type pairs (matrix F) => (H^c)":
 O1 hidden structure: Maker's graph inside a pair of classes need not be described by boundedly many classes (chains "x is adjacent to k, bit s+1 of x = bit s of k"); each refinement forces a further one.
 O2 slow cells, fast partners: loads that slow cells get inside one window are not visible to the claims at the fast cell. The deviations have mean 0 in each window, but for an adaptive choice of the order in which F falls they can add up for ALL cells (binary search). So C above is not a proof for general rules.
 O3 F-rows: with B labels a cell has exp(B) possible rows F_x., so an arbitrary rule makes more and more labels; merging by averages is false (A).
Way out that seems to work with NO regularity: a full-information game on finitely many types with all masses in which each type has three numbers (a,M,w): a = bound for its row of p, M = weighted load, w = open mass. Claims: rows, and the played pair. Virtual types = real cells, one to one (no merging, no splitting, no averaging), so the rule may be an arbitrary function of the history. Labels are only needed to aim the pair claims (potential argument of credit.tex, Theorem 2).

## MAIN RESULT (proof found, being written to fullinfo.tex)
Q_beta: finitely many types, masses m_i; each type has (a_i,M_i,w_i), start (1,0,1). Step: open pair i,j, amount mu (loads mu/m_i, mu/m_j <= h0); Maker names paid threats b_i <= a_i M_j, b_j <= a_j M_i; Breaker answers s_i+s_j+g <= beta(1-b_i-b_j)mu; a_i *= exp(-s_i/(m_i w_i)), M_i += a_j mu/m_i, m_i w_i -= s_i+g+beta b_i mu. Breaker wins if a_j M_i + a_i M_j <= 1 for all open pairs.
Theorem: Breaker wins Q_{beta0} (step bound h0 the same for all finite sets of types) => (H^c)_beta for all beta>beta0. Rule = arbitrary function of the history. Proof: virtual game with types = real cells, beta=(1+k)^3 beta0, slack by scaling; labels = rounded e_i = w~_i-(1+k)v_i+k only.
Corollary: the two-state criterion of paper/theorem3.tex is a rule for Q, so beta_Q <= 2.10814 and (H^c)_beta for beta > 2.10814 (credit.tex left this open).
Limits of Q: third parties get no credit (hits of rows on other types are ignored); no row claims on parts of the types.
- fullinfo.tex Sections 1,2 written (Theorem main, PROVED by hand, needs a second reading)
- fullinfo.tex Sections 1-3 written. Main theorem: PROVED (re-read step by step once). Prop: beta_Q in [2, 500000/237177=2.10814] (upper bound: rule of paper/theorem3.tex, uses its computer certificate). PROVED given that file.
- Coordinator's question (next): is beta_Q > 2? (no credit for vertices hit by row claims.) If yes: weakest addition that keeps the proof.

## beta_Q > 2 (proof found, to be written as fullinfo.tex Section 4)
Maker plan in Q for beta=2+e, e small. (F) "finishing": a type j with w_j > (beta/2)(1-M_j)^2 (+small) wins against almost fresh partners z (state ~ (1,0,1)): dM_j=1, dw_j >= -beta(1-M_j), so j is still open at M_j=1, and S=a_z M_j>1.
Star x plays partner y_1,y_2,... one after the other; each y gets only a load e' ~ sqrt(e). For y: dM_y = a_x, dw_y = -beta(1-a_x M_y)+s_x. By (F) Breaker needs s_x <= beta(1-a_x)+C sqrt(e) on average over the load of y. By (F) for x: total s_y is small, w_x ~ (1-M_x)^2. So u=1-a_x satisfies u' <= (beta u + C sqrt e)/((1-M)^2 - small): Gronwall => u = O(sqrt e) up to M_x=0.6. Two such stars: S = a M'+a' M >= 1.08 > 1. Maker wins.
Meaning: the missing thing is NOT (only) the credit for third parties: the stars may be tiny, then row claims at x give no noticeable credit to anybody. In the real game Breaker answers by closing the pairs star-star cheaply (claims aimed at a class of partners). So the weakest useful addition is aimed row claims.

## History-free F with aimed claims and third-party credit (insight; to be proved in fullinfo.tex Section 5)
Model R: type i has a state th_i in a compact ordered set, moves only forward, by <= C*load, only when i is played, chosen by Breaker with full history; F_ij = F*(th_i,th_j), F* fixed, decreasing. Row claims at i = lowering F(th_i,.) ; they are aimed (depend on th_k) and w_k falls for every k that is hit (full third-party credit, w_k = sum m F r).
TRANSFER WORKS, simply, if ln F* has mixed differences >= 0 (log-supermodular: a play of i lowers F_ik at most as much for an advanced k as for a fresh k). Reason: Breaker uses labels = old rounded-down states; then the real F is <= F* exactly, for all pairs, late or not; costs differ only by O(eps) + tiny mass of stale cells. No potential, no fast cells needed. Products a_i a_j and min(q_i,q_j) (rule M) are of this kind.
BUT the plan above seems to beat every such rule near beta=2 as well: supermodular gives F(x,x') >= F(x,o)F(x',o)/F(o,o). What is needed near 2 is the opposite: loaded-loaded pairs must be hit harder. Then the error sits exactly on pairs k,j that both moved a lot in the same window ("double stale"); mass tiny, cost tiny, but they can carry all of the load of a third cell i, so S_ij may be wrong within that window. This is the precise remaining obstacle for general F*.
- fullinfo.tex Section 4 written: Theorem: Maker wins Q_{2+1e-5} (PROVED by hand; explicit plan). Next: numerical check of the plan, then Section 5.
- Section 5 written: model R (fixed F(th_i,th_j), aimed, full third-party credit); Theorem: transfer if ln F has mixed differences in [0,K] (PROVED by hand); general F: open, obstacle = pairs with both labels old.

## FINAL STATUS
- PROVED by hand, no second reader: (1) Breaker wins Q_{b0} => (H^c)_b for b>b0; (2) beta_Q <= 2.10814 (uses certificate of paper/theorem3.tex); (3) Maker wins Q at 2+1e-5, so 2+1e-5 <= beta_Q; hence neither Q nor the method of paper/theorem3.tex can reach 2; (4) transfer for fixed F(th_i,th_j) with mixed differences of ln F in [0,K] (model R).
- NUMERICAL: plan of (3) played by a small program against 4 simple Breaker rules: Maker wins each time.
- HEURISTIC: rules with sign >= 0 cannot reach 2 either; loaded-loaded pairs must be hit harder.
- OPEN: fixed F without the sign (obstacle: pairs kj whose two labels are both old, they can carry the whole load of a third cell i); common generalisation of Q and R; value of beta_Q.
- Suggestion: extend credit.tex Theorem 1 so that Breaker may claim pairs between cells of large gain by name, without delay.
- Everything is in fullinfo.tex (Sections 1-6). The averaging idea A is refuted and not used.

## Check by a second AI agent
All four results of fullinfo.tex re-derived step by step: Theorem `main` (parts 0 to 7), Proposition `two` (compared with the definitions in paper/theorem3.tex; its computer certificate was not rerun here), Theorem `low` (final estimate recomputed: integral 1.2718, left side of the winning condition 1.0577 > 1), Theorem `sup`. No gap found.
The small program that played the plan of Theorem `low` against simple rules was not saved; the proof does not need it.
