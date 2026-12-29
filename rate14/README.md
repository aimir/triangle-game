# An error term of order n^(1/4)

`upper14.pdf` proves, with an absolute constant C and for all n ≥ 3,

    q*(n)  <=  sqrt(2n) + C * n^(1/4) * (ln n)^C.

Here q*(n) is the smallest q for which Breaker wins the triangle game on K_n (Maker claims one edge per turn and starts, Breaker q edges,
nobody may save claims). The bound before this one, in `rate38/`, has n^(3/8) in place of n^(1/4).

**The idea.** Breaker lets his free claims imitate Maker's plays, and he uses a few extra claims per turn for repairs. The question is how
few extra claims are enough. In `rate38/` time was cut into short windows, and at the start of each window every dangerous pair of the whole
board went on a list that had to be closed at once. That was expensive. Now Breaker goes from vertex to vertex: he always repairs the vertex
where most has changed since his last visit. So no vertex waits too long, however Maker plays, and a pair that is still open was fine at the
last visit. Section 1 of the paper says this in more detail.

**Why it stops at 1/4.** Look at one vertex. The number of Breaker's free claims there is only known up to an error of about q^(3/2), and the
extra claims must pay for this error. The same condition turns up in several other places of the proof, see Section 10. This is a remark
about the method. It does not show that n^(1/4) is the truth.

**How far to trust this.** Written by AI agents. **No person has checked it yet, and it is not in Lean.** What is in Lean (`formal/`) is
the main term, q*(n) = (√2 + o(1))·√n. The proof uses one theorem from outside, Theorem 5 of `rate38/robust.pdf`, and that one uses the
computer step in `paper/check/`. The constant C is huge and not computed. So this is a statement about the order of the error and not a
useful bound for concrete n.

| File | What it is |
|---|---|
| `upper14.pdf` (`.tex`) | the proof (38 pages) |
| `check_corner/`, `check_middle/` | reports by AI agents that had not written the text, with their programs. They refer to the two halves of the proof before these were put together; the versions they read are in the folders |
| `check_merged/` | the same for the complete text (the version they read is `upper14_frozen.tex`) |

What needed a repair according to the reports is repaired in the present text.
