# Second design of the transfer proof: run the proof of pairrule/s1.tex directly on the board

Status: DESIGN, worked out on paper by one AI agent, nothing here is checked by a second one. Purpose: avoid three weak points of the plan in calib/NOTES.md:
the comparison of two trajectories (a Gronwall argument whose constant may grow with the number of cells), fast rows (attack B1), and the lemma on passive claims for q (ln n)^2 rows.

## Main idea
The proof of s1.tex for a pair ab at a time T never compares trajectories. It uses (H) for earlier plays and a short list of inequalities about the rows of a, b and of their partners.
The multipliers of the certificate are bounded and there is a positive slack for fixed beta > 2 (at least 3e-7 in the certificate, .03 e >= .03 zeta near the axes).
So there is eps* = eps*(beta) > 0 such that the proof still works if each inequality of the list holds up to eps*. Errors do not accumulate in time.

List for an open pair ab, a partition P into cells Z of mass m_Z, D_x(Z) = scaled Maker density of row x in Z, H_x(Z) = open share:
 L1  S_ab <= sum_Z m_Z (D_a(Z) H_b(Z) + D_b(Z) H_a(Z)) + eps
 L2  closings of a in Z = free r + own forced c + rest >= 0; sum m_Z c_Z^i = beta int_i C_t dt (exact on the board); r_Z = beta int rho dD_a(Z) up to eps, also per level bin of a
 L3  a play a k_t closes at most D_{k_t}(Z) H_{a,t}(Z) + eps of Z (upper bound only! define the hits u' by the true relative losses; then H_a = (1-..)e^{-u'} exactly, and u' <= u is the good direction in all constraints: payment, coupling, <u> <= 2|i|)
 L4  payment: number of pairs s<t of partners k_s, k_t of a that are closed at time t is at least sum (1 - exp(-theta_st)) - eps, theta_st = beta <D_{k_s}(s), D_{k_t}(t)>
 L5  coupling: H_b(K) <= exp(-beta <D_b, D_K>) + eps for the cells K of the partners of a
 L6  Lemma "dense" for the rows k_t (follows from L2 for the row k_t and (H))
Also Lemmas "axis" and "both" of s1.tex use only these.

## Constants, in this order
eps* >> eps3 (share of repairs), theta0 >> delta (windows of delta n q turns, W = O(1/delta) of them; sigma_min = 2 delta/(beta eps3 theta0) << eps*) >> eps' >> eps'' (<< eps' eps3, delta eps3) >> 1/M (cells) >> c (calibration) >> 1/n.

## Rule
After Maker's play xy: (0) answer all threats. (1) repairs, at most eps3 q claims: the lists (a), (b) at the two rows just played, and the queue (c). (2) f_t = (1-eps3) q - #threats calibrated claims (one potential for all tests below).
(a) Fast pairs. sigma_x = (plays of x in the current window)/q. Claim every open pair xz with sigma_x >= sigma_min and sigma_z >= theta0 (or vice versa).
    Cost: at most 2 delta n/theta0 rows have sigma >= theta0, so x is served after O(sigma_min q) further plays; at most 2 delta n/sigma_min = beta eps3 theta0 n rows have sigma >= sigma_min, so z is served after O(theta0 q) further plays.
    Effect: in an open pair at most one row is fast. For a fast row a, all but O(sigma_min) q of its partners in this window changed by less than O(theta0) q in this window.
    A row that is slow can be replaced by its state at the start of the window (error O(theta0); extra closings at it only help). If a and b are both slow, S_ab <= S_ab(start) + O(theta0).
    So "prepare k, then play it with a at once" is impossible for fast a, and for slow a it touches only O(sigma_min + theta0) q plays per window, which the next partition sees.
(b) Atypical pairs: open pairs for which L1 or L3 fails by eps' with respect to the partition P_w of the window. Each row has at most eps'' n of them at any time (below), and the errors change only on the own clock of the rows
    (eps' q own plays, or eps' n passive closings: per turn about q rows get one passive closing each, so eps''/eps' claims per passive closing are affordable). So every open pair is typical up to 2 eps'.
(c) At the start of window w compute P_w (regular for the dense graphs: open pairs at all block times, free claims coloured by window and by the level bins of BOTH ends; cells also refine the level vectors of the vertices and all older partitions).
    Exceptional rows with respect to P_w: at most eps'' n. Claim all their pairs: eps'' n^2 claims, that is eps''/(eps3 beta) n q turns << window. Until a row is dead use the old partition P_{w-1} for its pairs (run (a), (b) for the old window a little longer).
    So "all but eps'' n rows" is good enough everywhere; no statement for q polylog rows is needed.

## Why each row has few atypical partners
* Fixed set Y (for example O_t(a) & Z), chosen after the fact: all but K q rows k have |N(k) & Y| = (calibrated claims of k in Y, weighted), by Corollary 2; and by regularity of the dense claim graph all but eps'' n rows k have claims proportional to |Y|. So for EVERY a, all but eps'' n partners k satisfy L3.
* N_T(a) against O(b), a fast in the window, b slow. Old part of N(a): a is not exceptional. New part: single row tests F(ak) = 1[k in Z] (1/s) sum_i sigma_i 1[k in O_start(b_i)], frozen during the window, for all samples b_1..b_s: n^{O(s)} tests, V_F = O(1/delta).
  If a had eps'' n atypical b's, a random sample of them would give a test that fails (the share of k for which the sample average is wrong is e^{-c s}; average over the sample both for the plays and for the claims at a). The claims at a are a bounded weight on Z, and O_start is regular on Z x B, so all but few b see the typical share. So for EVERY live a, all but eps'' n rows b satisfy L1. This replaces the intervals of n polylog turns in Theorem B of calibcheck/REPORT.md.

## Exceptional rows at a checkpoint (after the fact cells)
Test F_t(a,k) = 1_X(a) 1[(a,k) deviated from L3 for the cell Z at the last time when the level of a or of k entered a new bin, or a block began]. After the fact: X and Z only, 2^{O(n)} tests. V_F <= number of bin crossings = O(n/eps1), cost 2 q V_F = O(qn) << n^2 (Theorem A of the report).
So plays on deviating pairs = claims on deviating pairs/(eta q) <= (number of deviating pairs)/(eta q), which is small. Hence all but eps'' n rows have few bad plays. The same for L1 and L2.

## Passive claims (L4, L5) without the hard lemma
For X, K' large and after the fact (rows with the same clock history): the open pairs of X x K' lose, by plays xz, |N(z)&O(x)&K'| and, by plays k'z, |N(z)&O(k')&X|, both typical for all but few plays (previous paragraph). So
 d ln H(X,K') <= -beta d<D_X, D_K'> + errors, and errors add up in ln H (stop when H < eps). Hence L5 for all but eps'' n rows b; the others are killed at the checkpoint. A shortage of passive claims grows by at most O(delta) n per window beyond that (state precisely!).
In L4 take K' = members of the cell whose level at time t is at least the level of k_s at time s; N only grows, so D_K' >= the profile of k_s. Typicality of the open pair (a,k_t) turns the share in K' into the share in N_t(a).

## Points that need the most care
1. L4 when k_s or k_t was fast in the block of the play. 2. The passive shortage of a single row inside one window (rate of passive claims at a row: can Maker keep it at 0 for a time delta n q? loss at most O(delta) in ln H if the model rate is bounded; H_x(K) at the next checkpoint).
3. The sampling argument with weights omega_t (plays against claims at one row; f_t varies). 4. The perturbed form of s1.tex: write it as one proposition with an explicit list and check every use of (row1), (row2), Lemmas dense, pay, coup, axis, both, ext.
5. Overlap of two windows for rows that wait to be killed. 6. Free claims per level bin: classes of turns depend on the level of a (known before the claims).
