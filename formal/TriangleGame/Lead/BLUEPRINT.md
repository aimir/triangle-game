# Blueprint: `q*(n) - √(2n) → ∞`

The two results are in `Main.lean`:

    theorem maker_beyond_sqrt (A : ℝ) :
        ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℕ, (q : ℝ) ≤ √(2 * n) + A → MakerWins n q
    theorem qStar_sub_sqrt_tendsto :
        Tendsto (fun n : ℕ => (qStar n : ℝ) - √(2 * n)) atTop atTop

This is Theorem 1 of `lower/lower2.tex`. **The proof here is not the one in the paper.** The game layer and the star
are the same idea, but the hubs and the lemmas "round", "many" and "levels" are replaced by one shorter induction (step 3
below). So Lean confirms Theorem 1, but it does not check Lemmas 4 to 7 of the paper, nor Theorem 2 or the corollary. Lemma 3
(the star) is proved in a different form.

Notation: `d v` and `c v` are the numbers of Maker's and Breaker's pairs at `v`, and `z v = d v - c v / q` is the lead.

## 1. The game (`Force.lean`)

A position `Pos n` has two sets of pairs, `red` (Maker) and `blue` (Breaker). `Force q G p` says that Maker, who is to
move in `p`, can force a position with property `G` or win on the way. It is an inductive predicate:

* `done`: `G p` holds already;
* `threat`: an open pair completes a red triangle;
* `move e`: `e` is open, and `Force q G` holds after every answer of at most `q` open pairs.

`Force q (fun _ => False) p` means that Maker wins. `Force.bind` composes strategies. `Force.reach` adds what is true for
every play: both sets only grow, and Breaker has at most `q` new pairs for each new pair of Maker. So the number of turns is the
growth of `red`. `makerWins_of_force` translates into `MakerWins` for `q ≥ 1` (each turn uses up an open pair, so the fuel of
`FirstWins` is enough); `makerWins_zero` is the case `q = 0`.

## 2. The star (`Star.lean`; Lemma 3 of the paper)

`x` is the centre, `N` the set of its Maker neighbours, `d = |N|`, `u = q + 1 - d`, `R` the set of the `y` with `xy` open, `L = |R|`.
Let `T` be the number of blue pairs between `R` and `N`, and `F` the number of ordered blue pairs inside `R`. With a number `m` and

    α(u) = (4/m) (1 + u/(m+|u|)),      0 ≤ α ≤ 8/m,

the potential is `Φ = L - u(u+1)/2 - α(u) T - α(u)² F / 2`. If `Φ ≥ m² + m + 1`, then `L > 0`. Maker plays `xy` with a `y ∈ R` for which
`w(y) + α(u-1) f(y)` is at most the average (`w`, `f`: numbers of blue pairs from `y` to `N` and to `R`). Breaker must answer `d - w(y)`
threats, and `Φ` does not go down, because `α(u) - α(u-1) ≥ 1/L`. `L` goes down, so Maker wins at some point. This
replaces the sums over all turns in the paper; there is no set `P`, and no `v₀`, because no vertex has many Maker pairs.

`star_win`: Maker wins if `m ≥ 24` and `m² + m + 1 + (8/m) T + (32/m²) F + u(u+1)/2 + 1 + d(x) + c(x) ≤ n`. (Here `L ≥ n - 1 - d(x) - c(x)`.)

## 3. Large leads (`Count.lean`, `Levels.lean`; instead of Lemmas 4 to 7)

`Reaches b i`: for all `κ ∈ (0,1]`, `ε > 0`, `K ≥ 0`, `D` there are `μ > 0`, `D'`, `q₀` such that for `q ≥ q₀`, `3n ≥ q²`, every position with
`|blue| ≤ q |red|`, `|red| + εq ≤ q/20` and `d ≤ D`, and every set `X` of at most `Kq` vertices, Maker can force in at most `εq` turns a
position with `d ≤ D'` and a set of at least `μq` vertices that

* all have lead at least `b`, or
* are outside `X` and all have `d ≥ i` and `c ≤ κq`.

`Reaches b 0` is trivial (vertices without blue pairs). `Reaches b i → Reaches b (i+1)`: let `η = κ/16`. Maker keeps a set `U` of a
constant share of `q` vertices with lead at least `λ`; at the beginning they have no blue pairs and `λ = 0`. He uses `Reaches b i` with
`X ∪ U` for `X`, with a much smaller `κ` and with so few turns that most of `U` loses at most `η`. This gives a set `Y`. As `c(y)`
is much smaller than `|U|`, he can play a matching of `M = θq` pairs `yw` with `y ∈ Y`, `w ∈ U`. Breaker makes at most `Mq` claims in this
time, and at most `(2M)²` of them have both ends in the matching. So over the matched vertices

    Σ Δc(w) + Σ Δc(y) ≤ Mq + 4M².

If at least `ηM` of the `w` have `Δc(w) ≤ (1-2η)q`, they are the new `U`, and `λ` has grown by `η`. This can happen only `⌈b/η⌉` times
until `λ ≥ b`. Otherwise `Σ Δc(y) ≤ 4ηMq`, so half of the `y` have `Δc(y) ≤ 8ηq`; they now have `d ≥ i+1` and `c ≤ κq`.

With `i ≥ b + 1` and `κ = 1` the second case also gives lead `b` (`exists_leads`).

## 4. The end (`Main.lean`)

Let `n ≥ q²/2 - Aq` and `b = A + 7`. From the empty board Maker gets `μq` vertices with lead at least `b` and `d ≤ D`, in at most `q/20` turns.
On average over these vertices `x`, the neighbours of `x` have at most `Dq/(10μ)` blue pairs together. So for one `x` this holds, and
`star_win` with `m = √q` applies: all losses together are at most `(3/2 + 1 + 16/5) q + O(√q) < 7q`.

## Correspondence with the paper

| Paper | Lean |
|---|---|
| "we always assume that Breaker answers all threats" | constructor `Force.threat` |
| Lemma 3 (star) | `star_win`, with a potential, without `P` and `v₀` |
| Theorem 2 (explicit bound) | not formalized |
| Lemma 4 (hub) and winning hubs | not needed |
| Lemmas 5, 6, 7 (round, many, levels) | not needed; instead `force_matching`, `Matched.split`, `loop`, `reaches`, `exists_leads` |
| Theorem 1 | `maker_beyond_sqrt`, `qStar_sub_sqrt_tendsto` |
| Corollary (game with saved claims) | not formalized |
