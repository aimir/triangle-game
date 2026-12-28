# The pair rule with credit, and a pair criterion for the board

**NEWEST RESULT: s1.tex.** In the group model the pair rule keeps every pair below S = 1, for every beta > 2, all masses and all Maker plans: 1 - S_ab >= eta(zeta) > 0 with zeta = sqrt(1-2/beta).
PROVED, computer-assisted, written by one AI agent; a second one checked every step of the text by hand, read the checking program against the text and ran it (VERIFIED, 99 squares, 46.8 million cells). It does not use the inequality (T). A third one refereed it independently and confirmed the certificate with its own program with rigorous outward rounding (../s1check/). No person has checked it.
This settles the points marked OPEN below only for the statement "S stays below 1" in the group model; (T) itself stays false near beta = 2, and nothing is claimed for the board.
Files: s1.tex/.pdf (proof), s1all.cpp + s1cert_all.txt (certificate for all beta > 2), s1check.cpp + s1cert_z04.txt (smaller one, beta >= 2.0033), S1_NOTES.md (history), gen/ (how the certificate was found; not needed for the proof).

**CORRECTION (second version).** The inequality (T) is FALSE in the model of Section 3 for 2 < beta < 2.0516. PROVED in pair.tex, Theorem 1 (written by an AI agent, every proof in pair.tex re-derived by a second one). The violations are tiny, far below the resolution of the search in Section 3, which had reported 0.0000.
(T) with an error delta < beta/2 - 1 (the form that Section 1 needs) also fails for the pair rule when beta is close enough to 2: NUMERICAL, violation 7.83e-5 at beta 2.0001, where only 5e-5 is allowed (plan_viol_20005.txt, two independent programs agree). An earlier version of this correction said that the examples stay below the allowed error; that is true for beta >= 2.0005, but not nearer to 2.
So (T) for all pairs cannot give sqrt 2 with this rule. What is still possible, and enough for a win, because S grows continuously: (T) only at pairs with S >= s0, for a fixed s0 < 1. Then inequality (3) of pair.tex is the missing step. OPEN; NUMERICAL support in PROOF_NOTES.md.
The rule itself has not been beaten: S stayed at most 1 - zeta, the value of a single star, in all plans (NUMERICAL).

Labels: PROVED (argument given here, checked by its author only), NUMERICAL, OPEN. Written by an AI agent. Nothing here proves sqrt 2.
Units: beta = q^2/n, h(s) = s - s^2/2. O(a) = vertices y with ay unclaimed, N(a) = Maker neighbours of a.

## 1. A criterion on the board (PROVED)
For vertices a, b let W_ab = |O(a) & O(b)| and S_ab = |N(a) & O(b)| + |N(b) & O(a)|. If ab is open, S_ab is the number of threats after Maker claims ab.
**Criterion.** Let beta > 2 and let delta > 0 be small in terms of beta. Suppose Breaker answers all threats and keeps, for all pairs with S_ab <= q,
 (T) W_ab <= n - q S_ab + S_ab^2/2 + delta n.
Then he never faces more than q threats, so Maker gets no triangle.
Proof. W_ab >= 0 gives q S - S^2/2 <= (1+delta) n < q^2/2, so S stays away from q by at least a constant times q. S_ab starts at 0 and grows by at most 1 per turn, because Breaker's claims never raise it. So it never reaches q.
So "(T) can be kept for every beta > 2" would prove sqrt 2. Whether it can is OPEN.

## 2. Accounting for one pair (PROVED)
Scale lengths by q and numbers of vertices by q^2. Let U_ab = 1/beta - W_ab, x_a = |N(a)|, S = S_ab. (T) without the error says U >= h(S).
**Lemma.** Suppose that (i) U >= h(x_a) and U >= h(x_b) always, and (ii) whenever a play at a raises S by dS, U grows by at least (1-x_a) dS, and the same for b. Then U >= h(S) as long as S <= 1.
Proof. If S <= max(x_a,x_b), use (i). If S >= max(x_a,x_b), a play at a changes U - h(S) by at least ((1-x_a) - (1-S)) dS >= 0.
(i) is the star inequality. It holds if all q claims after a play at a, forced ones included, are worth their full number in the row of a (see 3).
(ii) is the problem: a forced claim aj does not lower W_ab if j is already closed to b.

## 3. The pair rule in the model with fixed groups
Groups with masses m_i, Maker densities D_ij, H_ij = share of pairs that are still open. A play of ab by dD closes, by threats, H_kb at the rate beta m_a D_ak H_kb and H_ka at the rate beta m_b D_bk H_ka. The other beta (1-S_ab) dD claims all go to the pair ab (S = DH + HD).
* PROVED: w_a = sum m_k H_ak <= 1 - beta h(x_a) for every group. A play of ab by dD closes in the row of a: beta m_b dD (1 - S_ab + Q_ba) = beta m_b dD (1 - Q_ab), and Q_ab = sum m_k D_ak H_kb <= x_a. All other effects only close more.
* NUMERICAL, only up to about 1e-4 (see the correction above; the exact form is false near beta 2): (T) in the form W_ab <= 1 - beta h(S_ab), for all pairs of groups. search.cpp looks for the largest violation (OBJ=1 open pairs, OBJ=2 all pairs): about 1.8 million plans with up to 6 groups at beta 2.02 and 2.2. What is found at step .01 is at most .0092 and is 0.0000 at step .0005; equality only at untouched pairs.
* NUMERICAL: largest S found at an open pair: .8996 at beta 2.02 (up to 9 groups) and .9491 at beta 2.004. A single star forces .9005 and .9553. The winning condition of ../credit (forced claims not counted in S) gives the same values.
* Controls: beta 1.9 is lost (S > 1), as it must be. Without any credit (MODE 2) the same search beats the rule at beta 2.02 after 2114 plans.
* plan_hand.txt: a plan made to break (ii) (two tiny stars on vertices that are loaded on a common set). Slack .0275 is left at the pair of the two stars.
* PROVED for two tiny stars a, b on untouched vertices: (T). (ii) holds there, because all threats at a lie at the partner.
* OPEN: a proof of (T) for the pair rule in general.

## 4. Why this is not yet a strategy for K_n
The rule knows the groups before Maker has shown them. If a plays one untouched vertex k, the rule closes a only to the group of k. On the board all untouched vertices look alike, and Maker can choose the groups later.
A direct try: weights that grow fast with the violation of (T), and Breaker claims the open pairs with the largest total weight. This pays for both ends of a play, because a claim xy also counts at both ends. By the lemma it works except for the loss in (ii).
HEURISTIC danger: vertices k in many small clusters, each cluster joined to its own small set J. If b has closed J, a play of a at another k of the same cluster forces claims into J, which is worthless for the pair ab. Breaker must notice such clusters and close them early. There are enough claims for that; a rule that does it, with proof, is what is missing.

Usage: g++ -O3 -march=native -o search search.cpp; OBJ=1 ./search beta mode seconds seed groups out.txt; replay: OBJ=2 ./search beta mode 0 plan.txt

## Note on blind.cpp (added later)
blind.cpp uses midpoint steps. If a half step closes a small pair completely, the pair can stay open just above the threshold for ever, which can give false wins for Maker at coarse steps. Found in ../blindtest/NOTES.md. Wins reported from blind.cpp at a coarse step need a replay at fine steps or with ../blindtest/.
