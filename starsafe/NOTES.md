# starsafe: is the set of star-safe positions viable for beta > 2?

Setting: model P (rho = credit for forced claims) and P0 (rho = 1 everywhere), as in ../rulem/rulem.tex and ../labels/labels.tex Section 4.

## Idea (HEURISTIC, starting point)
A position (types i with masses m_i, densities d_ij, survival F_ij) is *star-safe* if a tiny extra star, launched from a clone of any type (or from a fresh vertex), cannot reach S > 1 when Breaker answers it optimally at its centre.
Star-safe is necessary for Breaker. If from every star-safe position every play dd_ij can be answered so that the position stays star-safe, then Breaker wins (a pair with S_ij > 1 is a star with one more step).
Star from u with loads x_l and open shares f_l:  sum_l m_l df_l = -beta (1 - sum_l x_l F_lk - sum_l m_l d_kl f_l) dt  when leaf type k is played.
For constant F the first part integrates to beta (X - x.F.x/2): pairs closed among the leaves help Breaker; the loss is the integral of sum_l m_l d_kl f_l (levels of the leaves).
Farkas: the answer to dd_ij exists iff for every measure lambda on the tight centres u the weighted loss is at most beta (1-S_ij) times the largest weighted gain per claim over all pairs kl.
Small plays near the empty board: ../hcheck/NOTES.md has a proof for the linearised game (claims on the played pair suffice) and a dynamic program for two types.

## Plan (day 1)
1. Star game from a position: write exactly, small DP for few types, closed-form lower bound of the slack. 2. Envelope derivatives, viability LP and dual.
3. Numerical: rule that maximises the smallest slack against searches; controls on ../rulem/sched. 4. One tight centre, two tight centres, general.
Status words: PROVED / NUMERICAL / HEURISTIC / OPEN. Model P first.

## Result 1 (hand proof, being written into starsafe.tex; status here: DRAFT)
**The star-safe set is NOT viable, for every beta >= 2 (also for large beta, where Breaker has a winning rule).** So non-viability is no refutation of (Q): the bad position is reached only when Breaker has played badly before.
Position ("corner"): types K (level 1-eps on L), W2 (level 1-eps on N), Q, W1 (unplayed), dummy D. Open pairs only KQ KW1 KW2 QW1 QW2 LQ LW1 NQ, F=1 there; all else closed. m_K=m_Q=mu, m_W1=m_W2=w=theta beta eps^2, eps^2 << mu << eps.
S_KQ = S_KW1 = S_QW2 = 1-eps. Star of K must close K x W1 (cost w, budget beta eps^2 up to the danger), star of Q must close Q x W2 (same). Both are just possible. The play K x Q runs both stars at once with ONE budget: after level s*eps, s=.4, one needs
2 theta (theta+s-1)/(theta+s) <= s (after dividing by mu beta eps^2), which is false for theta=.95. Closing K x Q itself would serve both but costs mu >> w.
## Star lemma (PROVED, easy): order of the leaves drops out in P
Total claims (free+forced) at the centre up to load X (X_l = part of the level on l) are beta(|X| - X.F.X/2), whatever the order. So a star is stopped iff (<=) there is a choice phi(X), non-increasing in X, with
sum_l m_l rho_l(X) phi_l(X) >= U(X) := U_0 - beta(|X|-X.F.X/2), rho_l = 1-beta(dX)_l, and (FX)_k + sum_l m_l d_kl phi_l <= 1 for all k with phi_k rho_k > 0. Necessary: such phi exists for each single X (a small LP).
NUMERICAL check of Result 1 (corner_lp.py: LP over all Breaker answers, star of K and star of Q, switch time free): beta 2.02, eps .001, mu 3e-5, theta .95, s .4: excess of S over 1 in units of eps = +.042, +.078, +.086 at 10, 20, 40 steps (grows with finer steps). beta 10, eps .0002: +.042 at 10 steps. theta .5: -.46 (no win), as expected.
Stronger version (DRAFT, goes to starsafe.tex): threshold 1-eta instead of 1 (0<=eta<=eta0(beta)), w=theta beta (eta+eps) eps, mu = sqrt(eta+eps) eps, and K, Q, W1, W2 all of level (1-eta-eps)/2, so that also U_u <= g(x_u) holds for all types. Holds in P and in P0.
One-play threshold at the corner: theta <= 8/9 (s = theta/2 is the worst level). HEURISTIC.
Logic: "star-safe set not viable" + "reachable after bad play of Breaker" does NOT give a Maker win from the empty board. (Q) is about the largest viable subset. For beta > 8/3 Breaker wins P (pair claims, levels <= 1-zeta < 1/2) and the star-safe set is still not viable.
starsafe.tex written: Theorem (non-viability, all beta>=2, eta-version, needs), star lemma. To do: re-check every line, numerical check of the second position.
NUMERICAL checks of the theorem's position (all four special types at level (1-eta-eps)/2): corner2.py/.txt (generic LP over all answers): excess +.042 eps at 10 steps, +.078 at 20 steps, for eta = 0, 1e-4, 1e-3, beta 2.02 and 5, P and P0; theta .6: -.33. safe_check.cpp/.txt (random stars against the rule in the proof): max S-(1-eta) = -.0475 eps for theta .95; control theta 1.2: +30 eps.
Every line of starsafe.tex re-derived once by the author after writing (corrections: converse in Prop. select, convention in the levelling corollary).
HEURISTIC: one tight centre can fail as well. If S_KQ = 1-nu, the budget of K x Q goes to 0 with nu, but a third type w whose star goes through K loses slack at a fixed rate (T_K(w) grows by m_Q F_wQ dd).
HEURISTIC: adding (1-S_uw)^2 >= I_uw (twin potential) does not help either: the position satisfies it for eta > 0, eps << eta^1.5.
Reason why this is no real plan in P: K,Q,W1,W2 are small sets; a sensible Breaker closes small x small for almost nothing.
Next: numerical test of a rule that serves star values: minimise sum_u m_u exp(lambda v_u), v_u = value of the star from u (cheap simulation with a few centre rules and leaf orders).
Slack rule (slack.h, ssearch.cpp) NUMERICAL, work in progress: danger D_u = -(beta/2)(1-v)^2 if the star stops at v<1, = open mass left if S passes 1; plain star = -(beta-2)/2. Rule: claims minimise sum m_u exp(lam D_u), needs lam >= 1000 (almost lexicographic). First tests at beta 2.05: danger stays at -.0249 (= plain star -.025) on a star plan; control (all claims on the pair) is beaten in 60 s: D = +.31, +.17 at fine steps.
starsafe.tex/.pdf complete (5 pages): Lemma 1, Prop. 2, Cor. 3 (star in P: order drops out, sufficient and necessary conditions), Theorem 4 (non-viability; status PROVED by hand, not refereed by anybody else), Prop. 9 (P is won by Breaker for beta > 8/3, so non-viability is no evidence against (Q)).
Running: ssearch at beta 2.05 with lam 3000, macro step .01, star step .01, seeds 11 (3-4 types), 12 (4-6 types), 1500 s each.
BUG found and fixed in slack.h: weights m_u exp(lam D_u) fell below a tie-break constant when D < -.007, so the rule stopped caring at D = -.0069 (it looked like a loss of slack for every beta). With normalised weights the same plan gives D = -.035 to -.07 at beta 2.02 to 2.1, better than the empty board. All earlier search values with this rule are void.
NEW INPUT (credit/credit.tex, model L^c): budget and open mass with credit for forced claims, but S in the winning condition counts F_kj also at pairs with rho_kj = 0, capped by the mass with rho > 0 (per colour). Plan: (1) repair the star values of the slack rule (policy 5 of the centre jumps when levels tie; add policies "close c1, then c2, then level"); (2) search in P again, with positive control; (3) switch PC=1: S^c with ONE colour in the winning condition and in the star values, budget beta(1-S^P). Position of Theorem 4 has F = 0 at all closed pairs, so S^c = S^P there.
Slack rule repaired: the "win" D = +.06 to +.25 on a 4-type plan at beta 2.05 was an artefact (tie between levels in centre policy 5). With 6+K^2 centre policies D stays <= -.036 there (plain star -.025). Earlier search values are void again.
RESULT 2 (P; exact star danger, trajectory integrated numerically; oneplay.py): the GREEDY SLACK RULE (in every step the claims that keep the smallest star slack largest) LOSES. Empty board, a type A of mass m plays only A x A, rest R untouched, then a tiny star from A. beta 2.05, m .03: danger D goes from -.025 to +.0443 (500, 2000, 6000 steps: .0444, .0443, .0443), D > 0 = the tiny star wins against every centre (converse part of Prop. 2). Pair rule in the same play: D <= -.0250 (= empty board). Greedy loses for beta 2, 2.02, 2.05, 2.1 (D = .069, .059, .045, .020), not at 2.15 (-.004), best m about .12.
 Reason: a play inside a small type pays beta(1-S)dx/2 per vertex, the vertices need beta(1-S)dx. Claims on A x R lower the danger faster now, but only closing A x A stops the play. A star clone does not see this. So "largest slack now" is the wrong target even on the first play; this is a defect of the rule, NOT a Maker plan against every Breaker.
Next: hybrid H(pi): share pi of the claims on the played pair, the rest by the slack rule. Test in P and with PC=1.
Hybrid H(pi) = share pi of the claims on the played pair, rest by the slack rule (env PI in ssearch.cpp). beta 2.05, NUMERICAL:
 * positive control: pair rule alone (mode 1), 90 s search: D = +.2798 / +.2898 at steps .0025/.00125 (macro) - beaten, stable.
 * H(.5) in P, search 500 s, macro step .01, 3-5 types: best plan D = +.0234 (step .0025, star .005), +.0413, -.0075 (.00125/.005), -.0044 (.00125/.0025): slack falls from -.025 to about -.004, no stable win.
 * H(.5) with PC=1 (S^c, one colour), 500 s: best D = -.0117. The switch was tested on a hand-made position (capped sum .1900 as computed by hand); in the replayed plans z1-z4 no pair with F > 0 is closed by force, there P and PC agree.
 * Coarse steps (.01) give false values up to .86 which vanish at .0025.
Plan z4 against H(.5) in P: D at (macro, star) step (.0025,.005) +.0413, (.00125,.005) -.0075, (.00125,.0025) -.0044, (.0006,.0025) +.0196. NOT converged: undecided whether H(.5) keeps any slack there. (That last replay ran as a third process for under a minute.)
HEURISTIC, relation of L^c to P. (i) In L^c a row claim (x,R,s) multiplies p_x by exp(-s/(m_x(w_x(R)+tau))). If the whole class R is closed to x, w_x(R)=0 and F falls to eps for s = m_x tau ln(1/eps), almost for free. So S^c > S^P matters only in classes that are partly closed to x. (ii) There, if a share u of the neighbours of i in the class is not yet covered, T^c = min(F,u) x load <= F x load, and F x load is what P books for a type pair as long as rho > 0; paid threats lower the open mass by the same amount as in P; paying less than T^c gives Breaker one free claim for each forced one. So on the level of Breaker's CLASSES the two games look the same, and sparse plays inside a class give Maker nothing beyond P. What L^c really asks in addition: the rule in P must work with a bounded number of classes (B, D fixed before the number of cells). Not proved; to be checked: misdirected credit (Maker may lower r at other pairs than those of the threats).
CORRECTION to Result 2: the scan that gave "best m about .12" had left m at .03. Correct scan (oneplay.txt): best m = .04; greedy rule loses at beta 2 (D .0705), 2.02 (.0608), 2.05 (.0463), 2.1 (.0221), 2.14 (.0028), not at 2.15 (-.0021). Hand check beta 2.05, m .03, x .121, F_AR .887: open mass .860 > claims .817.

## Final status (replaces the status lines above)
1. ANSWER. The set of star-safe positions is NOT viable, for every beta >= 2, in P and P0 (starsafe.tex, Theorem 4), also with a small margin eta. Status: PROVED by hand by the author, re-derived once by the author, LP check with control (corner2.txt); nobody else has checked it. Remark after it: same proof for P_c (S^c of the L^c type in the winning condition, budget with credit).
   This does NOT refute (Q): the position needs bad play of Breaker before. Prop. 9: for beta > 8/3 Breaker wins P although the star-safe set is not viable.
2. The rule "keep the smallest star slack as large as possible" loses P from the empty board after ONE play A x A (m .03 to .04), beta up to about 2.14. NUMERICAL (exact star danger, integrated trajectory; final position checked by hand). A defect of this rule, not a win against every Breaker.
3. Hybrid H(pi) (share pi on the played pair, rest by star slack), beta 2.05, 3-5 types, searches of 500-800 s. NUMERICAL, NOT CONVERGED:
   H(.5) in P: seed 61 best D -.0256 (no loss); seed 41 (plan_z4) between -.0107 and +.0413 depending on steps, -.0107 at the finest (.0006/.00125).
   H(.5) with PC=1: best -.0001, at finer steps -.0068. On this plan P and PC give equal values.
   H(.3) in P: plan_s71 +.0218, +.0181, +.0181, and -.0010 at the finest star step. At beta 2.02: best -.0023 (plain star -.010).
   So the slack of the empty board (-.025) is mostly used up on some plans; no plan with S > 1 was found, and no claim that H survives is made.
   Positive control: the same search beats the pair rule, D = +.29 (plan_control, stable at three step sizes).
   Known plans (../rulem/sched plan3, plan4, plan5, closed_stars; beta 2.05, steps .005): largest S .875, no win.
4. The PC runs say little: in the replayed plans hardly any pair is closed by force with F > 0. A search that aims at such pairs was not made.
5. FAILED: frozen pair with S = 1 (exact duality with the star of the other end); first four versions of the slack rule (step errors, stale leaf orders, a tie-break constant, a tie in centre policy 5). All values obtained with them are void.
Where a referee should look first: Lemma 7 (other claims change S only by O(kappa eps); closing K'W1 is forced), Lemma 6 phases A-C, order of the small parameters eps, kappa = sqrt(nu), mu = kappa eps, w = theta beta nu eps.
Files: corner2.py (LP), safe_check.cpp (random stars), oneplay.py (Result 2), slack.h + ssearch.cpp + runplan.cpp (hybrid rule, search, replay), plan_*.txt.
  g++ -O3 -march=native -ffast-math -o ssearch ssearch.cpp ; PI=.5 HS=.0025 ./ssearch 2.05 0 0 0 0 plan_z4.txt .00125 0   (replay; last argument 1 = pair rule; PC=1 for S^c)
(Numbering: after the remark on P_c was inserted, the statement on beta > 8/3 is Proposition 10, not 9, in starsafe.tex.)

## Check by a second AI agent
* Theorem 4 (star-safe positions are not viable, beta >= 2, P and P0) with Lemmas 5 to 7, the remark on P_c and Proposition 10: re-derived step by step, no gap. They do not use Proposition 2.
* ERROR FOUND in the first part of Proposition 2 (sufficient condition for holding a star): it compared only the total claims up to a moment, which would allow saving claims for later. Corrected: the condition must hold play by play. The second part (necessary condition, used for the slack-rule loss) was right.
  Corollary 3 stays true and has a new direct proof. The correction and the new proof are by the second agent and have not been checked by anybody else.
* The first half of Proposition 2 must therefore not be used to call a star "held". Where slack.h takes a star as held, it is NUMERICAL evidence only.
* oneplay.py rerun at beta 2.05, m .03: D = +.0443 for the greedy rule, -.0250 for the pair rule. The searches were not rerun.
