# Log: S < 1 for the pair rule (finished; the proof is s1.tex, sections 1-11 are history)
Labels: PROVED / DERIVED (paper algebra, not yet written out) / NUMERICAL / HEURISTIC / OPEN. Notation of pair.tex.

## 1. Reduction to beta = 2 (DERIVED)
Scale m' = lambda m, D' = D/lambda with lambda = beta/2 ... total mass 2/beta < 1, S unchanged. So "beta > 2" = "beta = 2 and a group of mass 1 - 2/beta that Maker never touches". From here on beta = 2.
## 2. Correction to the numerical margin in pair.tex (NUMERICAL, to be rechecked)
Two complete stars a, c on J in opposite orders, then b plays c: S = 1 - (theta - exp(-theta)) x_b, s_b = exp(-theta) x_b, theta = pi/2. So the margin of (3) is of order s_b^2, not .74 s_a s_b, when s_b -> 0.
## 3. New accounting (DERIVED)
d_t = x_a - <D_a,H_k> at the play t of a (deficit). The wasted threat-threat part <c,c'> is paid by the deficits of a and b, because
|c|^2 = 2 int int theta_st, theta_st = 2<D_s,D_t>, and deficit = int int (1-exp(-theta_st)). Exact payment for small theta, factor kappa = (1-exp(-theta))/theta otherwise.
Coupling: with u = 2Dp, v = 2Dq: <p,v> = <q,u>.
## 4. Global identity (DERIVED, one line)
A play ab closes, over all ordered pairs, exactly 2 beta m_a m_b dD (free beta(1-S), forced beta S). So sum_j m_j (1-w_j) = beta sum_j m_j x_j, hence the average level sum m_j x_j <= 1/beta. (Near-complete stars have total mass <= 1/2 + small.)
## 5. Static LP (NUMERICAL, coarse grid, scratch programs)
Variables: vertex types (p,q,forced closings u,v,free closings r,r'), constraints: closings of a >= 2 int (1-A) dt, deficit pays K2 |u|^2 with K2 = kappa/2, coupling <p,v>=<q,u>. Max of S over x_a,x_b using only S <= 1 for earlier pairs:
K2 = .5: S <= .85; .25: <= .86; .1: <= .91; .03: 1.10; 0: 1.31. So S < 1 follows if kappa >= about .2, i.e. if theta(k,k') = 2<D_k,D_k'> <= about 5 for the partners k,k' of a (weighted with H_a).
Obstacle: theta is bounded only if the density D_kj <= 1/(2 min(1-S_kj)) is, that is only with an induction hypothesis 1-S >= rho(min(s,s')).
Consequence to be worked out: for beta >= beta_1 the hypothesis S <= 1-zeta' alone bounds D by 1/(2 zeta').
## 6. First closed argument (DERIVED on paper, to be rechecked line by line; works for zeta about .22, i.e. beta near 2.108)
Normalised: beta = 2, total mass 1, untouched mass zeta^2, S_ab = 1-zeta at time T, all S <= 1-zeta' before.
U = 1-W >= 2h(x_a) + 2X + E, X = int f_s(1-s)ds - int int f_s (1-t) M(s,t), f_s <= exp(-theta_s), theta_s = int M dt, int int M <= P.
E = 2D_a+2D_b-V >= - max_u [(1-e^{-u})^2 - kappa u^2] (pointwise in the vertex j!), kappa = (1-e^{-Theta})/Theta, Theta = (1-zeta)/zeta.
L = int f theta <= s_b min(LambertW(P/s_b), ln(1+Q/s_b)). (R1) 2 zeta s_b <= delta^2+2 zeta delta with delta = s_b-P, so P,Q are not near their maximum.
### 6a. Derivation (checked once on paper; numerics of the scalar inequality below)
Rows: a plays k_t at x_a = t, b plays c_s at x_b = s. d_t = t - <D_a,H_k> >= 0, d'_s the same for b. n^b_s = 2 D_c g (forced closings of row b per unit x_b), ct = int f_{c_s} n^b_s ds <= 1,
phi_t = ct_{k_t}. Exact accounting gives
(I) 1-W >= 2h(x_a) + 2[int f_s(1-s)ds - int (1-t)phi_t dt] + 2 int(1-phi)d + 2 int f d' - <ct, c^phi>, c^phi = int (1-phi_t) n^a_t dt.
With u = int (1-phi_t) 2D_{k_t} dt, v = int f_s 2D_{c_s} ds: c^phi <= 1-e^{-u}, ct <= 1-e^{-v}, int(1-phi)d >= (kappa/4)<u^2>, int f d' >= (kappa/4)<v^2>,
kappa = (1-e^{-Th})/Th, Th = (1-zeta)/zeta' (because D_kj <= 1/(2 zeta') and x_k <= 1-zeta).
M(s,t) = n^b_s(k_t): phi_t = int f_s M ds, int int M <= P, f_{c_s} <= exp(-int M(s,t)dt). So int phi <= s_b lam, lam e^lam <= P/s_b, e^lam <= x_b/s_b.
(R1) (1-x_a)^2 - zeta^2 >= 2 zeta' s_b + 2 int d. Same with a,b exchanged.
NUMERICAL (scratch): these inequalities contradict S_ab = 1-zeta for zeta >= about .15, that is beta >= about 2.046. Next: write it up, then use a stronger induction hypothesis (1-S >= rho in the middle) to go lower.
## 7. MUCH stronger route: vertex LP + dual certificate (NUMERICAL so far, exact inequalities DERIVED)
For a fixed pair ab and time T (all S <= 1-zeta before) each vertex j has: hits u_j = 2 int D_{k(t)j} dt by own plays of a, free closing r_j, final f_j <= (1-r_j)e^{-u_j}, own hit-closings c_j, r+c+f<=1, p_j = r_j/(2 rho_j), rho = 1-S at the play. Same for b.
Row constraints: <c> = 2 int C_t dt (C = <D_k,H_a>), int d_t >= (kappa/4)<u^2>, <u> <= 2(1-zeta)x_a, levels t in [0,x_a] each used with density 1.
COUPLING (decisive): split b's plays by the value f_c of the partner c; for a weight G(f): 2 int G(f_c)<p,D_c> ds <= int G(f_c) ln(1/f_c) ds, because f_c <= exp(-2<p,D_c>).
Maximise S = <p,g>+<q,f>: numerically S <= .76 at zeta=.1 (target .9), <= .94 at zeta=.05 (target .95); with time resolution and 4-5 classes <= about 1.02-1.06 even if kappa=0 and zeta->0, and <= .84 if kappa >= .1.
So beta_1 about 2.001 seems reachable with the constant hypothesis S <= 1-zeta alone. For all beta>2 one needs kappa >= about .05 uniformly (density of D near the axes).
## 8. Idea for ALL beta>2 (to be tested): split hits by density of the play kj
Let rho1 be fixed. Increment dD_kj is "thin" if 1-S_kj >= rho1 at that moment, else "dense".
Thin part: D^T_kj <= 1/(2 rho1), so int d_t >= (kappa/4)<(u^T)^2> with kappa = kappa(1/rho1), independent of zeta.
Dense part: 1-rho1 < S_kj <= x_k + x_j, so k is at level > 1-rho1-X_j (X_j = final level of j): the measure of dense plays of k on {X_j <= X} is <= X+rho1.
Global identity (exact while S<=1): sum_j m_j X_j = (1 - sum m_j w_j)/2 <= 1/2. So not all vertices can have a high level, and dense hits are limited.
Vertex LP gets the attribute X_j with <X> <= 1/2. No hypothesis besides S<=1 is used.
### 8a. Result of the test (NUMERICAL): idea of section 8 FAILS as it stands
Vertex LP with attribute X_j (5 levels), rho1 = .05,.1,.2, zeta -> 0: value about 1.10 (> 1) and the multiplier of <X> <= 1/2 is 0: dense hits on vertices of average level 1/2 are compatible with all constraints used.
With the hypothesis 1-S >= min(rho0, lambda min(s,s')) the dense hits can fall only on near-complete stars (mass <= about .55) or come from the last tau levels of k; even then the LP gives 1.07 (.93 without dense hits). So for ALL beta>2 one needs an extra bound for these hits.
## 9. Gap found in the LP of section 7: vertices with r>0 AND f>0 (partially closed) were left out. For fixed other data the vertex value is convex in the closing measure and convex in f inside a class, so one has to add states with f at a class border. To be added before any claim.
## 10. FIRST CERTIFICATE: z = .04, beta_1 = 2/(1-z^2) = 2.003206 (s1check.cpp + s1cert_z04.txt)
Correction to section 1: lambda = 2/beta (not beta/2). Correction to 6a: route 1 needs zeta >= about .142-.145 (beta >= about 2.042).
The gap of section 9 is closed: extreme states of one side of a vertex are "open" (hits only) and "hits, then ONE free closing down to f = 0 or f = a class border"
(hits after the closing never help: with fixed p the value falls with the final height, because phi(h)/h is increasing).
One time cell, 6 classes; 8 boxes in (x_a,x_b) suffice; corner lemma for x_a > 1-z-.0148. s1check: VERIFIED (292000 cells, .1 s).
NUMERICAL test of the chain on about 10^8 (pair, box) cases of random and optimised plans: all constraints hold up to errors that go to 0 with the step (.01, .0025, .0005); vertex values stay below y0 by >= .0027.
With 12 classes and one time cell z = .03 fails at (.75,.7) (.986 > .97).
## 11. IDEA for ALL beta>2 (being tested): hypothesis 1-S_kl >= lambda max(min(x_k,x_l), 1-max(x_k,x_l)) (capped at rho0).
Then plays with 1-S < y use only levels x_k <= y/lambda or x_k >= 1-y/lambda, so with L = 1/(2 rho1): <(D_k-L)^+> <= nu = rho1/lambda, and
int d_t >= (kappa/4)<(u^T)^2>, u^T = hits of min(D,L), kappa = rho1(1-exp(-1/rho1)) UNIFORM in beta. Excess hits: measure <= 2 nu per unit of play, unpaid.
Near the axis (x_b=e, x_a=1-d): f-mass <= d^2, s_b <= min(e, d/sqrt(lambda)), P >= e(1-o(1)), so 1-S >= max(d, sqrt(lambda) e) - o(e): the hypothesis reproduces itself for lambda<1.
### 11a. (NUMERICAL) the idea of section 11 seems to CLOSE for all beta>2 (zeta -> 0, uniform)
Vertex LP with zeta=0, rho >= eta(e), eta(e)=min(rho0, lambda e), e=max(min(x_a,x_b),1-max(x_a,x_b)); truncation rho1 <= rho0 is free in every box (nu=rho1/lambda, K2=rho1(1-exp(-1/rho1))/2).
Middle: rho0=rho1=.08, lambda=.8 gives 1-S >= .11 at (.75,.7) (need .08). Near the axis (x_b=e, x_a=1-d e): with lambda=.3, rho1 = .1 e ... .3 e the LP gives 1-S >= .43e (d=0), .56e (d=.15), .65e (d=.3), .79e (d=.6), 1.09e (d=1) > .3e: self-reproducing at small scale (tested e=.002).
Scaling of the dual near the axis: y0 = Y/e, y_a(t) = yhat(t) - 2 y0 (1-t), a_i = y0 + alpha_i, om_a <= y0, everything else O(1).
### 11b. Plan of the full proof for ALL beta>2 (NUMERICAL evidence complete, to be certified)
Hypothesis H: 1-S_kl >= eta(e_kl), e = max(min(x_k,x_l), 1-max(x_k,x_l)), eta nondecreasing, eta(e)<e, eta(e) >= lambda0 e for small e, top value about .08.
First time of equality for a pair ab; show strict inequality: (1) middle and scales e >= 2^-8 by the vertex LP certificate with zeta=0; (2) e <= 2^-8 by an analytic lemma.
(1) numerics: eta = (.05,.027),(.1,.05),(.15,.07),(.2,.08) const; 8 classes: 1-S >= .090 at (.72,.7), .092 at (.75,.72) (need .08); near the axis (1,.1): .0538 (need .05).
(2) analytic lemma (DERIVED): d=1-x_a, e=x_b, D=int d_t: <f>+E_a+2D = d^2; s_b <= sqrt((d^2-2D)/lambda0) (since rho_s >= lambda0 s);
   P >= int(1-A_s)ds - <f+e_a>/2 - <c,n>/2; plays of b with f_c near 1 hit only vertices with H_b near 1, so they are spread over mass O(1) and lose only O(e^1.5);
   1-S >= d - (e^2+2d^2)/2 + N exp(-nu/N - sqrt(2D/(kappa N))) - sqrt(2BD/kappa') - sqrt(nu' B), N = e-s_b, B = d^2+e^2, nu=rho1/lambda0, kappa about rho1, rho1 free. For lambda0=.4 this is > lambda0 max(d,e) for e <= about .002.
Consequence if all certified: 1-S_ab >= eta(zeta) > 0 for ever, since e >= 1-max(x) >= zeta.
### 11c. Status: lemma (2) derived completely; grid evaluation (NUMERICAL): for e <= 2^-8, lambda0 = .36 the lower bound is >= .394 e (worst d=.375, 2D=.45 d^2). LP at scales e = .004 ... .1 gives 1-S >= .50 e or more (need .37-.50).
Next: certificate tree over (x_a,x_b) with zeta = 0, one truncation rho1 per box (program names s1all.cpp / s1cert_all.txt).
### 11d. Certificate for ALL beta>2, in progress
eta knots (.01,.0036),(.05,.0235),(.1,.05),(.15,.07),(.2,.085), constant after. Verifier s1all.cpp (tree of squares in (x_a,x_b), per box: rho1, class borders, multipliers).
The hardest region [.5,.75]^2 is VERIFIED (5 boxes, 2.0 million cells, 1.1 s). Analytic lemma for e <= 1/256: checked by monotone boxes, (1-S)/e >= .391 > .36.
Rest of the tree: generator running.
## 12. RESULT: certificate for ALL beta>2 VERIFIED (s1all.cpp + s1cert_all.txt; 99 squares, 46.8 million cells, 16 s)
Statement: 1-S_ab >= eta(e_ab) >= eta(zeta) > 0 for all pairs, all times, every beta>2, original pair rule. Written up in s1.tex.
Practical remarks for the generator: near the corner (1,0) the multipliers must be allowed to be of size 1000-6000; best rho1 about (.07+.25 d) e.
Status: PROVED, computer-assisted (sections 1-11 above are the history; labels there such as "to be rechecked" or "in progress" are superseded by s1.tex).
Near (x_a,x_b) = (1,1) the vertex LP is > 1 and cannot work (dense hits are unpaid there); that corner is done by hand: S_ab <= Phi(1-x_a)+Phi(1-x_b) (lemma in s1.tex).
### 12a. Checks of the certificate
- First version of the certificate (81 squares) FAILED in at least 9 squares by up to .002: the oracle of the generator underestimated the maximum. The generator now calls the checker for each square.
- Final version also VERIFIED with allowances for rounding x 10 and U,V up to 36, and in 80-bit arithmetic (same subdivision, y0 changes by <= 5e-10). Not interval arithmetic.
- Controls: with y0 lowered by .0005 / .002 / .01 the checker rejects 6 / 32 / 95 of 99 squares. Changing one multiplier by 10 % is often still accepted (3 of 4 trials): every set of multipliers that passes the check is a valid certificate.
### 12b. Tests (NUMERICAL)
- 4.9 million random and optimised histories of one vertex, all 99 squares, second program: max of M-y0 = -.00027.
- Random and structured plans, steps .01 / .0025 / .0005: M <= y0 violated by .0093 / .0018 / .00006 (relative), goes to 0 with the step; the other inequalities hold (once -.002 at step .02).
- Lemma "dense" is practically NOT tested (no plan makes D_kj > L; largest left side .005 nu). It rests on its proof.
- Smallest (1-S)/eta = 1.96 (an incomplete star with x_a = .9 gives 2). The optimiser was weaker than random search, so this says little about sharpness.
### 12c. OPEN
Transfer from the group model to the board; interval arithmetic; a check of the reduction to extreme states (lemma "ext") by somebody else: done by a second AI agent, no gap found.
