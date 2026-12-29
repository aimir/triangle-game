# A better lower bound

`lower.pdf` (4 pages) proves that Maker wins the original game a little beyond the star bound of Chvátal and Erdős:

    q*(n)  >=  sqrt(2n) - 1/2 - C * n^(-1/6) * (ln n)^(2/3),

compared with sqrt(2n-2) - 3/2 for the star. As far as we know the star was the best lower bound since 1978.

**Why it matters.** Lüderssen, Nießen and Rathke (arXiv 2609.38138) showed that the star bound is the exact threshold if Breaker may save
claims for later turns. So the two games have different thresholds, for all n outside a set of density 0.

**The idea.** After Maker's first edge ab Breaker does not know whether a or b will be the centre of a star. One of the two gets at most half
of his claims, and Maker goes on there. After a few such turns there is a vertex that is almost q claims behind, and there Maker plays the star.

**How far to trust this.** Written by AI agents. No person has checked it yet, and it is not proved in Lean. The error term is small only for very large n
(with the constants in the paper the bound beats the star from about n = 6.5·10^10 on).
