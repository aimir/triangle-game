# A rule without memory: F = F*(D)

WORK IN PROGRESS. Nothing here is a proof, and nothing here is about the real game directly. Labels: PROVED (short argument given), NUMERICAL, HEURISTIC.

## Idea
Model P0 (no credit for forced claims): types with masses m_i, Maker densities d_ij, F_ij = share of pairs that Breaker has not claimed, S_ij = sum_k m_k (d_ik F_kj + d_jk F_ki); a play of an open pair by dd gives beta (1-S_ij) m_i m_j dd claims.
Let Breaker keep F equal to a fixed function F*(D) of the present densities, whatever the order of the plays was. With V(D) = open mass = sum over pairs of m_i m_j F*_ij(D) (half for i=j) he can do this if
 (1) F*(0) = 1, 0 <= F* <= 1, F* does not increase in any density,
 (2) -dV/dd_ab <= beta (1-S_ab) m_a m_b (half for a=b) at every reachable D, for every pair ab with F*_ab(D) > 0.
PROVED (directly from the definition): (1) and (2) for a smooth F* imply that Breaker wins P0 for this beta. S <= 1 at open pairs follows from (2), because the left side is >= 0. All conditions are linear in F*, except "only where the pair is open".
Whether such an F* exists for every beta > 2 is OPEN. It could fail even if Breaker wins, because a rule may use the history.

## Beta = 2, small densities (HEURISTIC)
If F* is linear near D = 0, a tiny star forces F* = 1 - 2D to first order: all claims on the played pair. Protection of other pairs can only start at second order.

## Two large types on a grid (two2.py, star.py) NUMERICAL
Linear programs; closed pairs are found by iteration; second order in the step, so a solution is not a guarantee.
star.py adds a necessary condition: from every reachable D a tiny star out of either type must be stoppable.
Controls: one tiny type (mass .01, two2.py, 12 steps): no solution at beta 1.90, 1.97; solution at 2.03, 2.10. Mass .3 at beta 1.9 (star.py, 8 steps): no solution, the star condition fails by .05 = (2-beta)/2, as it must.
| mass of the first type | beta | steps | result |
|---|---|---|---|
| .2, .3, .5 | 2.02 | 8 | solution |
| .3 | 2.005 | 8 | solution |
| .3, .5 | 2.02 | 12 | solution |
| .1 | 2.3 | 8 | solution |
| .1 | 2.02 | 8 | none found, not settled |
| .05 | 2.02 | 8 | none found (coarse grid for so small a type) |
| .1 | 2.1 | 12 | none found in 500 s, the star condition is still violated by .006 |
| .05 | 2.1 | 12 | none found in 500 s, violated by .026 |
| .3 (control) | 1.97 | 12 | none, violated by .015 = (2-beta)/2, as it must |
Weak point: two types only. Maker cannot split a type into parts with different histories, and the known plans that beat simple rules use three to six types.
A first version (two.py, not kept) charged each step at its worst moment and failed even in the star case; its values are void.

## Any number of types (net.py) NUMERICAL, running
(2) is a local condition, so it can be tested at random reachable D for many types, tiny ones included (stars are then covered). net.py fits a monotone network to it. Results will be added here.

## What fullinfo/ says about the shape of F*
fullinfo.tex, Theorem `low`: if claims at a vertex fall on all its partners alike, Maker wins for beta slightly above 2. So F* must close pairs between two loaded types faster than a product a_i a_j would. This is a test for every candidate: ln F(x,x') - ln F(x,0) - ln F(0,x') must be negative for large x, x'.

## Small sets: the grid was at fault (NUMERICAL)
In star.py the density d_AA of a small type A runs up to 6, so its inner pairs close within one grid step. star3.py (with two3.py; environment variable TOP0 = 1.5) uses a range that fits and demands that every pair is closed at the end of its range (a restriction for Breaker, so this is on the safe side).
| mass | beta | steps | result |
|---|---|---|---|
| .05 | 2.1 | 10 | solution (star.py had found none) |
| .1 (control) | 1.95 | 10 | none, as it must be |
| .05 | 2.02 | 12 | none found, not settled: here the slack of a star is .01, about the size of the grid error |
Shape: in the solutions for masses .3 and .5 at beta 2.02, pairs between two loaded types are closed faster than a product would close them. Example (.3, levels .18 and .44): F_AB = .764, product of the two single values .971. This is the sign that fullinfo.tex asks for. It is an observation about solutions that the solver happened to return, not a proof that every solution looks like this.
