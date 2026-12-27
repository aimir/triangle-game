# Towards sqrt(2): what is known, what fails, the main lead (working notes; heuristic unless marked PROVED)

Units: beta = q^2/n. Degrees in units of q ("level" x_v), vertex sets and Breaker degrees in units of n ("mass").
One Maker play uv = 1 unit of Breaker claims (= q edges). Raising one vertex by level dx with all q claims at it closes beta*dx of its mass.
U_v = vertices joined to v by an unclaimed edge, w_v = |U_v|/n. S(u,v) = (|N(u) cap U_v| + |N(v) cap U_u|)/q = threats if uv is played.

## Facts
F1 PROVED (paper/theorem2.tex): q* <= (1.462+o(1)) sqrt n, i.e. beta = 2.1361 suffices.
   Tools there: potential lemma; QR lemma (random claims: |N cap U_v| <= sum over w in N of the survival probability of vw, +eps q,
   for all but O(log n) v per set N, against an adaptive Maker); cleaning (each vertex can get rid of eps*n risky pairs in time).
F2 (star) If some v has w_v > (beta/2)(1-x_v)^2 + eps, with fresh partners x in U_v that are open to N(v), Maker wins by a star at v.
   So at beta = 2+delta every vertex must satisfy b_v >= 2x_v - x_v^2 - O(delta) at all times ("v is tight" if equality).
F3 (accounting) In a play uv at levels x,y with all threats real: threats use x+y, free claims are g = 1-x-y. u needs 1-x, v needs 1-y.
   The threats give x to v and y to u, so u and v each still need g: every free edge must serve TWO needy vertices.
   Hence at beta = 2+delta any free edge with a non-needy end is a loss for the partner, and each vertex can absorb only O(delta) loss.
F4 (cherry credit) The threat edges closed at v go to N(u): each earlier partner z of u gains an edge it did not need.
   Total credit created is sum_v x_v^2 (mass units). If the pair zv was already closed, the play has fewer threats and u gets a surplus instead.
   Neither is used in F1. By Cauchy-Schwarz a set X of mass xi raised to level c through partners Y creates at least (xi c)^2/|Y| >= (xi c)^2.
F5 (exhaustion) If A and Y are both needy and Breaker prefers free edges inside A x Y, then to raise A from 0 to c Maker needs
   |Y| >= about 2c - c^2, because otherwise all A x Y pairs get closed and he cannot continue.
F6 The pairs {u,w} with x_u + x_w >= 1 number at most (sum of levels)*n, since 1{x+y>=1} <= x+y. That is why beta = 2 suffices with a bank.

## What fails
X1 Mirror strategy (free edges uniformly on like(u) x like(v)): beaten for beta < 8/3 by the FORCED attack:
   raise centres B by stars on Y to levels c close to 1-a; then play u (level a) against b in B with S(u,b) ~ 1, so all claims are forced onto u x N(b), N(b) in Y.
   Do this for U1 with partners B1, then U2 with partners B2. At level 1/2 the pairs U1 x U2 are open with S ~ 1.
X2 Purely local bookkeeping (level, survival probability) needs a small hedge at fresh vertices, which costs beta about 2.133.

## Why the FORCED attack seems to fail at beta = 2+delta against a smarter Breaker
 mass(U_i) = p, gap eta = 1-a-c. Capacity: |B_i| ~ p/(2 eta). Exhaustion of U_i x B_i forces eta^2 <= p, so |B| ~ sqrt p.
 Cleaning U1 x U2 costs each b in B2 about 2 p eta ~ p^{1.5}, while the cherry credit on B is of order |B| ~ sqrt p. So credit beats cost.
 If B_a is prepared only just before it is used, Y already carries credit from earlier rounds and can pay for hedging B_a uniformly.
 So unhedged high-level sets come from a single pass over fresh vertices. None of this is proved for general Maker strategies.

## Target
Either a Breaker strategy for every beta > 2 (probably: potential + hedges paid from credit + preference for dangerous pairs + cleaning),
or a Maker strategy that wins for some beta > 2 (this would show that banking matters asymptotically).

## Added later (heuristic, fluid level, beta = 2)
G1 Exact balance. Let f(x) = 2x - x^2 be the star need. Total Breaker degree is 2*sum(x_z), total star need is sum f(x_z),
   so the total surplus is exactly sum x_z^2 (the cherry credits), whatever both sides do, as long as no claim is wasted.
G2 If each vertex at level x had random closings of size x^2 (survival 1-x^2 towards every set), then every open pair would satisfy
   S <= (a+b)(1-ab) <= 1 for all levels a,b in [0,1], with equality only at the star (1,0). So "credit x^2 = hedge x^2" would give sqrt 2.
G3 Obstacle: the credit is not freely available. If the centres B rise in lock-step and use a new partner class Y_s at each level s,
   later credits fall on classes that are never used again, and all claims of b are needed at Y_s: no hedge is left.
G4 But then b is closed to all of Y, so its open set has mass <= (1-c)^2, and the forced edges b-b' close B x B at the same time.
   Second-order terms (M^2) of cost and gain are of the same size here, so a decision needs exact, not leading-order, accounting.
G5 A star at a fresh v against a set A at level a with A x A open: Breaker survives iff mass(A) <= (1-a)^2, and star safety of A
   gives exactly mass(A) <= (1-a)^2. Another exact tie at beta = 2.

## Ideas H1-H6 (hand analysis, nothing here is proved)

- **H1 star safety costs nothing by itself.** Breaker claims pairs between two needy vertices. If the needy
  vertices are pairwise closed, one end of Maker's edge is not needy and the other end can take all free claims.
- **H2 a neutral potential.** P_z = (1/n) sum over w in U_z of 1/((1-T_z(w))^2 - T_w(z)^2), wanted <= beta/2.
  Exactly neutral for the star and for uniform growth. Too strong in general: in state G5 a fresh vertex has P > 1
  although Breaker is safe. The true condition is a deadline condition (for every t the mass of w in U_v with
  T_w(v) >= t is at most (1-x)^2 - t^2), not a sum.
- **H3 star at v is a peeling game** on H = Maker graph inside U_v: at level s Breaker removes total 1-s and must keep
  the maximum degree of H at most 1-s.
- **H4 low levels are harmless.** Vertices below level delta/4 need nothing, so Maker needs masses depending on delta.
- **H5 the position to fear.** U1, U2 at level x0 > 1-1/sqrt2 with full T, and B at levels in [1/2, 1-x0] with B-B and
  B-U open, mass(B) <= x0^2. From there U1 x U2 reaches S = 1. Whether Maker can get there above beta = 2 is open.
- **H6 minimal hedging.** S <= 1 needs only rho(x) = max(0, 2x-1) random closings, since then
  a s(b) + b s(a) <= 1 with s(x) = min(1, 2(1-x)). The wasted other ends cost at most n/8 per vertex, against a surplus
  of x^2 n >= n/4 once x >= 1/2. So on average there is room to spare at beta = 2; the loss is only in the timing.
