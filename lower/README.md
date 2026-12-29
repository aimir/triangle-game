# Lower bounds: Maker gets arbitrarily far beyond the star

**Theorem** (`lower2.pdf`, 10 pages). q*(n) − √(2n) → ∞. So there is no upper bound of the form √(2n) + O(1).
There is also an explicit bound: q*(n) ≥ √(2n) − C·n^(-1/8).

For comparison: the star of Chvátal and Erdős (1978) gives √(2n−2) − 3/2. As far as we know nobody had a better lower bound before December 2026.

**Why it matters.** Lüderssen, Nießen and Rathke (arXiv 2609.38138) showed that the star bound is the exact threshold if Breaker may save
claims for later turns. In the original game the leading term is the same, √(2n). But now we know that the two thresholds are different for all large n, and that their
difference tends to infinity.

**The idea.** Say that a vertex with few Maker edges has *lead* A if Breaker has claimed A·q fewer edges there than q for each of Maker's edges. A star that starts at such a vertex
wins for q up to about √(2n) + A − 3/2. So Maker wants a large lead at one vertex, after few turns.

He first plays many edges from a new vertex x. Breaker must answer at x, so the other ends of these edges are left almost alone: almost all of them have a lead close to 1.
Let y be one of them, and let W be an older set of vertices with a larger lead. There are too many pairs between W and all these new vertices, and Breaker cannot close them all.
So Maker can play y against some w in W, then against another one, and so on. Each edge gives +1 to both ends, and Breaker can take away only 1 in total. If he lets y
grow, then y overtakes W after a few turns. If he stops y by closing it to all of W, then these |W| claims are missing at the vertex that was just played, and its lead grows by |W|/q.
In both cases Maker gains a fixed amount, and he can repeat this as often as he likes.

**What is missing.** The proof gives no useful speed: the difference grows extremely slowly. The best upper bound that we have is √(2n) + C·n^(1/2−c) (`polyrate/`). The truth lies somewhere between.

**How far to trust this.** Written by AI agents. No person has checked the texts yet. **The theorem q*(n) − √(2n) → ∞ is proved in Lean** (`formal/TriangleGame/Lead/`, how to check it: `formal/README.md`).
The Lean proof gets the large leads in a different and shorter way, so it confirms the theorem, but not every lemma of `lower2.pdf`; the short proof is described in
`formal/TriangleGame/Lead/BLUEPRINT.md`. The explicit bound with n^(-1/8) and the comparison with the game with saved claims are not in Lean.

| File | What it is |
|---|---|
| `lower2.pdf` (`.tex`) | The theorem above |
| `lower.pdf` (`.tex`) | The first, simpler version (4 pages): q*(n) ≥ √(2n) − 1/2 − C·n^(-1/6)·(ln n)^(2/3). A good start for reading |
| `ref/`, `check2/` | Reports on both texts, with scripts and logs |
