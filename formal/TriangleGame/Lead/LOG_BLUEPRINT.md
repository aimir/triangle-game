# Blueprint: `q*(n) ≥ √(2n) + ln(n)/250 - C`

The result is in `LogBound.lean`:

    theorem qStar_ge_sqrt_add_log : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → √(2 * n) + Real.log n / 250 - C ≤ qStar n

This is Theorem 1 of `lower/lower3.tex` (with `1/250` in place of `1/1000`). The idea is the one of the paper
(the ladder); the bookkeeping is different, see the table at the end. The game layer `Force` and the star `star_win` are
those of `BLUEPRINT.md`.

Notation: `d v` and `c v` are the numbers of Maker's and Breaker's pairs at `v`; the lead is `d v - c v / q`; `out W E`
is the set of the pairs of `E` without an end in `W`.

## 1. The star with an exceptional set (`Ladder.lean`)

`star_win` counts all blue pairs inside `R` (the `y` with `xy` open). After the ladder there are far too many of them,
but almost all have an end in a small set `P`. So we need a star that does not use `P`.

* `Force.of_blue`: if Maker wins, then he also wins with fewer blue pairs.
* `star_win_off`: give Breaker all pairs `xy` with `y ∈ P`, and use `star_win`. This costs `|P|` pairs at `x`, and then
  `R` is disjoint from `P`. So `F` is only twice the number of blue pairs outside `P`.

In `star_win` the waste costs `M² + (32/M²) F + (8/M) T + …`, where `M` is the parameter `m` of `star_win`. With
`F ≤ 2 (K+2)² q²/4096` and `M² = (K+2) q / 8` this is `(K+2) q/8 + (K+2) q/8 + O(q)`. So `α = 1/4096` is small enough (the
paper has `1/240²`).

## 2. Parameters

`K` is the number of steps, and everything else depends on `K` and `q ≥ 2^(120 K)`:

    m = ⌊q/4096⌋,   D = 2^(20 K),   r = 2^(19 K),   N i = q 2^(K + 18 (K - i)),   N 0 = q r.

`Params` lists the few inequalities that are used. All of them are of the form "polynomial in `K` ≤ `2^K`", so there are
no real powers.

## 3. The ladder (`Ladder.lean`)

`Ladder i p` (before step `i = 0, …, K-1`): no loops, all `d v ≤ D`, `|blue| ≤ q |red|`, `|red| + N i ≤ N 0`, and there
are disjoint sets `P` and `Y` with `|P| ≤ i m`, `|Y| ≥ N i`, at most `i (K+2) m q` blue pairs outside `P`, and `d v =
i`, `c v ≤ 2 i m` for all `v ∈ Y`.

*One step* (`ladder_step`). Choose `W ⊆ Y` with `m` vertices, and `Z = Y \ W` (`Start` collects what is true at this
moment). Maker plays `T = 2 N (i+1)` pairs `vw` with always a new `v ∈ Z`, and `w ∈ W` with `d w < D`. The invariant
after `j` turns is `Run j p` (degrees) and `Low`: the sum of the leads over `W` is less than `(K+1) m`.

* `Start.exists_open`: at most half of the `w` have `d w = D`. The blue pairs inside `Y` are those outside `P` before
  the step and those of this step. They are too few to close all pairs that Maker may use.
* `Run.out_le`: `Low` gives at most `(K+1) m q + m²` new blue pairs outside `W`. (Each turn adds `1` to the sum of the
  degrees in `W`, and `q` claims at `W` would take away this `1`, up to the `m²` pairs inside `W`.)
* `Start.win`: if `Low` is false after a turn, the average lead in `W` is at least `K + 1`. As `d w ≤ D`, at least `m/D`
  vertices of `W` have lead at least `K` (`card_rich_ge`), and Maker wins with the star (`win_of_lead`). `Force q (fun _
  => False)` gives `Force q G` for each `G`, so `ladder_step` does not have to say where the step stopped.
* `Start.finish`: at the end of the step a played `v` has at most `m` new claims to `W`, and all but `N (i+1)` of them
  have at most `m` other new claims. This is the new `Y`.

*After `K` steps* (`force_of_params`) all `v ∈ Y` have lead at least `K - 2 K m / q`, and `win_of_lead` applies again.

`win_of_lead`: let `O` be a set with `m ≤ D |O|` whose vertices have lead at least `K - 2 K m / q`. By `exists_quiet`
(from `Main.lean`) one `x ∈ O` has at most `2 D |blue| / |O| ≤ 10⁴ D² q r` blue pairs at its neighbours. This is much
less than `q √q`. Then `star_win_off` applies if `n ≥ q²/2 + 5q - 0.74 K q`.

## 4. The end (`LogBound.lean`)

`force_ladder`: Maker wins if `K ≥ 20`, `2^(120 K) ≤ q` and `n ≥ q²/2 + 5q - 0.74 K q`. For given `n` let
`h = ln(n)/250 - 6`, `q = ⌊√(2n) + h⌋` and `K = ⌊log₂ q / 120⌋`. Then `0.74 K - 5 ≥ h`, because `0.74 / (240 ln 2) > 1/250`.

## Differences from the paper

| Paper | Lean |
|---|---|
| `α = 1/240²`, `K = ⌊ln q / 300⌋`, `N₀ = q^(11/10)` | `α = 1/4096`, `K = ⌊log₂ q / 120⌋`, `N 0 = q 2^(19K)`, no real powers |
| each `w ∈ W_i` is played less than `Δ_i` times in step `i` | one bound `D` for all degrees in the whole game |
| Maker stops when there are `(K+1) m q` extra claims | Maker stops when the average lead in `W` is `K + 1`; the bound for the extra claims follows |
| Case I: average of `z(w) - (m/F) f(w)` | first the many `w` with lead `≥ K`, then `exists_quiet` |
| Lemma 2 (star with `P`) | `star_win_off`, from `star_win` |
| `ln(n)/1000` | `ln(n)/250` |

So Lean confirms Theorem 1 of `lower3.tex` (with a better constant). It does not check the numbers in the paper. The form of the star lemma in the paper, with
`4000 + 60√A₀ + 16A₁^(2/3)`, is not proved in Lean either.
