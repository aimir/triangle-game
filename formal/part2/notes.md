# What the formal proof says about the text

These are remarks for whoever works on `paper/sqrt2.tex`. They come from the work on the Lean proof in this folder.

## Which statements are covered

The final theorem on `q*(n)` is proved in Lean without any gap, and so is the theorem on two rows (Theorem 2 of the
paper) for finite `Ω` and finitely many plays. No statement of the text turned out to be false.

The proof on the board follows `simplify/v2/sqrt2.tex` and `finite.tex`, not the present text of the paper. Since then the
paper has changed some steps on the way: one threshold in step (3) instead of two, another choice of the vertices that are
served in step (6) with a shorter proof of the lemma on loads, and good classes in the definition of a table, with
one line instead of three cases for (R2). These versions are not checked in Lean. The theorem does not depend on them, because
the Lean proof is complete in itself.

## The table

All 19 lines hold with the numbers of `simplify/v2/check/table.txt`. The certificate in `TriangleGame/Row/CertData*.lean` works in
rational numbers and leaves a slack of at least `5·10⁻⁶` in every cell. This
includes line 19, which one of the two programs could not decide. So it was not necessary to raise the bounds `y0` of the
lines 16 to 19 by 0.00025, but it does no harm either.

## Shorter arguments

**Fact 3 (hits cost waste).** The text leaves out the first and the last tenth of the plays with partner in `𝒢`, gets a
bound with a logarithm, and passes from sets to functions at the end. One can cut the density at a constant height
instead, and this works for functions `φ` at once.

Fix `t` and let `M = ⟨E_t, φ⟩ ≤ 1`. Of a play at level `s` in the row of the partner keep the fraction `min(1, 4s(1-s)/M)`.
With the weight `s(1-s)` the density of the plays is at most 1 by (R2), so what is kept has a density of at most
`min(E_t, 4/M)`. What is lost is at most `∫ (1 - 4s(1-s)/M)⁺ ds ≤ M/3`. So `⟨min(E_t, 4/M), φ⟩ ≥ (2/3) M`. Let `Ê_t` be
`min(E_t, 4/M)` times the factor at most 1 that makes this an equality. Then

- `⟨φ Ê_t²⟩ ≤ (4/M)(2/3) M = 8/3`, and so `θ = ⟨φ Ê_s, Ê_t⟩ ≤ 8/3`;
- `1 - e^{-2θ} ≥ (9/28) θ` for `0 ≤ θ ≤ 8/3`, because the left side is concave in `θ`;
- `Δ ≥ (9/28) ⟨φ (∫ Ê_t dt)²⟩ ≥ (9/28) ⟨φ, ∫ Ê_t dt⟩² / ⟨φ⟩ = (9/28) (⟨u, φ⟩ / 3)² / ⟨φ⟩`.

This is `⟨u, φ⟩² ≤ 28 ⟨φ⟩ Δ`. No logarithm and no sum over level sets is needed. With the exact slope at `8/3` the
constant would be below 24.2. In Lean: `Row/Cut.lean` and `pay` in `Row/Facts.lean`.

**Calibration.** The minimum `m_t` and the numbers `v` and `d` are not needed. The induction works with the statement
"`Φ_t ≤ 1 + q G_t(e)` for *every* open pair `e`". Let `e` be open after turn `t`. All free claims `e'` of the turn have
`G_t(e') ≤ G_t(e)`, so the first-order change of `Φ` is at most `f_t (G_t(e) - G_t(e_t))`. If `G_t(e_t) ≤ G_t(e)`, use
the induction hypothesis for `e_t`, otherwise use it for `e`. The remark on `m_{t+1}` in the last turn of the game is not needed
either. In Lean: `pot_le` in `Board/Calibration.lean`.

**From the table to rows.** The state `G_t` is defined in the text as a minimum over all earlier plays. It can be given by a
formula that depends only on the block. In the Lean proof, which uses the errors `e'` of `finite.tex`, it is
`G_t(L) = (H^j(K,L) - μ₃ - e'(K,j,L))⁺`. In the present text the corresponding choice would be
`G_t(L) = min(𝐇^j(K,L), exp(-β Σ_Z m_Z D^{≤j}(K,Z) D^{≤l}(L,Z)))`, with the largest `l` such that `τ_L^l ≤ τ_K^j + 5/R`: (T4) says
directly that it is close to `H^j(K,·)`, and (R3) follows from (T2). The same functions serve as `f` and `f'` in (R4). (This second
formula is not checked in Lean.)

**Tests for the last two windows.** They do not have to be cut off at the end of the window. The bound `n/ℓ` for the number of
services of `x` holds for the whole game, so it is enough that the tests vanish before `s⁰`.
