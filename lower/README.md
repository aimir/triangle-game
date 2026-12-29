# Lower bounds: Maker gets arbitrarily far beyond the star

**Theorem** (proved in Lean). q*(n) ≥ √(2n) + ln(n)/250 − C for all n ≥ 1, with a constant C. `lower3.pdf` (3 pages) proves the same with 1/1000 in place of 1/250. So the error term is at least of order log n, and there is no upper bound of the form √(2n) + O(1).

The older text `lower2.pdf` (10 pages) shows q*(n) − √(2n) → ∞ without a speed, in a different way, and q*(n) ≥ √(2n) − C·n^(-1/8).

For comparison: the star of Chvátal and Erdős (1978) gives √(2n−2) − 3/2. As far as we know nobody had a better lower bound before December 2026.

**Why it matters.** Lüderssen, Nießen and Rathke (arXiv 2609.38138) showed that the star bound is the exact threshold if Breaker may save
claims for later turns. In the original game the leading term is the same, √(2n). But now we know that the two thresholds are different for all large n, and that their
difference tends to infinity.

**The idea.** Say that a vertex with few Maker edges has *lead* A if Breaker has claimed A·q fewer edges there than q for each of Maker's edges. A star that starts at such a vertex
wins for q up to about √(2n) + A − 3/2. So Maker wants a large lead at one vertex, after few turns.

*Order log n* (`lower3.pdf` and Lean). Suppose that there is a set Y of many more than q vertices that all have the same lead. Maker picks a small set W of αq of them, with a small constant α,
and plays the vertices of W against new vertices v of Y, each v once. If Breaker does not pay at W, then the leads in the small set W become large, and Maker wins with a star there.
If he pays at W, he can take away at most α from the lead of each v, because there are only αq pairs between v and W. So all these v now have a lead that is larger by almost 1.
There are fewer of them, but only by a constant factor. So Maker can repeat this about log n times.

*The older way* (`lower2.pdf`). He first plays many edges from a new vertex x. Breaker must answer at x, so the other ends of these edges are left almost alone: almost all of them have a lead close to 1.
Let y be one of them, and let W be an older set of vertices with a larger lead. There are too many pairs between W and all these new vertices, and Breaker cannot close them all.
So Maker can play y against some w in W, then against another one, and so on. Each edge gives +1 to both ends, and Breaker can take away only 1 in total. If he lets y
grow, then y overtakes W after a few turns. If he stops y by closing it to all of W, then these |W| claims are missing at the vertex that was just played, and its lead grows by |W|/q.
In both cases Maker gains a fixed amount, and he can repeat this as often as he likes.

**What is missing.** The constant 1/250 is small, so the bound says nothing for values of n that occur in practice. The best upper bound that we have is √(2n) + C·n^(1/4)·(ln n)^C
(`rate14/`). The truth lies somewhere between.

**How far to trust this.** Written by AI agents. No person has checked the texts yet. **The theorem above and the older theorem q*(n) − √(2n) → ∞ are proved in Lean** (`formal/TriangleGame/Lead/`, how to check it: `formal/README.md`).
The Lean proof of the theorem above follows the idea of `lower3.pdf` with other numbers, so it confirms the theorem, but not every number in the text.
The Lean proof of the older theorem gets the large leads in a different and shorter way, so it confirms that theorem, but not every lemma of `lower2.pdf`; the short proof is described in
`formal/TriangleGame/Lead/BLUEPRINT.md`. The explicit bound with n^(-1/8) and the comparison with the game with saved claims are not in Lean.

| File | What it is |
|---|---|
| `lower3.pdf` (`.tex`) | The theorem above, with 1/1000. It uses the star lemma (Lemma 3) of `lower2.pdf`, with its proof there |
| `lower2.pdf` (`.tex`) | q*(n) − √(2n) → ∞, and the star lemma |
| `lower.pdf` (`.tex`) | The first, simpler version (4 pages): q*(n) ≥ √(2n) − 1/2 − C·n^(-1/6)·(ln n)^(2/3). A good start for reading |
| `ref/`, `check2/`, `check3/` | Reports on `lower`, `lower2` and `lower3`, with scripts and logs |
