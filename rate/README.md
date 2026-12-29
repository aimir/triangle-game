# An explicit rate

`sqrt2_rate.pdf` proves, with absolute constants c, C > 0 and for all n ≥ 3,

    sqrt(2n-2) - 3/2  <=  q*(n)  <=  (1 + C/(ln n)^c) * sqrt(2n).

`paper/sqrt2.pdf` only has q*(n) = (√2 + o(1))·√n. The theorem in Peter Graham's independent paper
([doi:10.5281/zenodo.25735000](https://doi.org/10.5281/zenodo.25735000)) has no rate either.

The proof is the one of `paper/sqrt2.pdf`, with all error terms of Part II made explicit. `changes.diff` shows every change against
`paper/sqrt2.tex`.

**How far to trust this.** Written by AI agents. Another AI agent that had not written it checked every estimate of Part II again and found no serious
error; the report is `ref1/REPORT.md`, and its small corrections are made. (The report speaks about the text before these corrections, so its
line numbers are a little off.) **No person has checked it yet, and the Lean proof in `formal/` does not cover the rate.**

The constants are not computed in the paper. According to the referee the proof gives c = 1/113, or safely 1/200, but this is not written out, and
the bound is better than the older ones only for astronomically large n.

A later version with a much better error term is in `polyrate/`.
