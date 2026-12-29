# A polynomial error term

`sqrt2_poly.pdf` proves, with absolute constants c, C > 0 and for all n ≥ 3,

    sqrt(2n-2) - 3/2  <=  q*(n)  <=  sqrt(2n) + C * n^(1/2 - c).

This is stronger than `rate/sqrt2_rate.pdf`, where the relative error is a power of 1/ln n, and than `paper/sqrt2.pdf`, which has
q*(n) = (√2 + o(1))·√n. The theorem in Peter Graham's independent paper
([doi:10.5281/zenodo.25735000](https://doi.org/10.5281/zenodo.25735000)) has no error term.

**What is new in the proof.** Part I is unchanged. In Part II the vertices are no longer divided into classes, because the number of
classes was exponential in 1/κ. Instead the rows of the board are replaced by smooth rows that no test from a list can distinguish from
the true ones (Section "Smooth rows"), and the weights in Breaker's potential function are cut off. Then all parameters are powers of κ
or of n. `changes.diff` shows every change against `rate/sqrt2_rate.tex`.

**How far to trust this.** Written by AI agents. Two other AI agents that had not written it checked it: one recomputed Part II line by
line (`ref1/REPORT.md`), the other tried to break the new smoothing step (`ref2/REPORT.md`). Neither found a serious error; their small
corrections are made (the reports speak about the text before that, so line numbers are a little off).
**No person has checked it yet, and the Lean proof in `formal/` does not cover the error term.**

The exponent c is not computed in the paper. By rough counts of both referees it is tiny (below 1/10000), so this is a
statement about the order of the error and not a useful bound for concrete n.
