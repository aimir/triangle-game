# An error term of order n^(3/8)

*There is a better bound by now, with n^(1/4): see `rate14/`.*

`upper38.pdf` proves, with an absolute constant C and for all n ≥ 3,

    q*(n)  <=  sqrt(2n) + C * n^(3/8) * (ln n)^C.

Here q*(n) is the smallest q for which Breaker wins the triangle game on K_n (Maker claims one edge per turn and starts, Breaker q edges,
nobody may save claims). In `polyrate/sqrt2_poly.pdf` the error term is n^(1/2-c) with a tiny c (below 1/10000).

**The idea.** Breaker is in danger only near one kind of pair ab: a is almost finished and b has hardly started. For all other pairs he has a
reserve of a constant share of q, so a constant precision is enough for them. The older proof used the same high precision for the whole
board, and that was expensive. The new one uses high precision only near the dangerous pairs, and there it compares a few numbers on the
board itself. Section 1 of the paper says this in more detail.

**How far to trust this.** Written by AI agents. **No person has checked it yet, and it is not in Lean.** What is in Lean (`formal/`) is
the main term: q*(n) = (√2 + o(1))·√n. The constant C is huge and not computed. So this is a statement about the order of the error and not
a useful bound for concrete n.

| File | What it is |
|---|---|
| `upper38.pdf` (`.tex`) | the proof (27 pages). It uses two things from outside: two short lemmas and some definitions from `polyrate/sqrt2_poly.pdf`, and one definition and one theorem of `robust.pdf` |
| `robust.pdf` (`.tex`) | Part I of `polyrate/sqrt2_poly.pdf` once more, now with room for errors. `upper38` uses Definition 4 and Theorem 5 of it, and repeats the proof of Theorem 1 with another constant. The computer step of Part I (`paper/check/`) is used here, too |
| `discrepancy.pdf` (`.tex`) | a lemma that `robust` uses in its Section 4 to show the limits of the method. `upper38` does not need it |
| `check_robust/`, `check_sections_2_to_7/`, `check_sections_8_and_9/` | reports by AI agents that had not written the text, with their programs. They refer to older versions. What needed a repair is repaired in the present text |

What is known now: √(2n) + ln(n)/250 − C ≤ q*(n) (proved in Lean, see `lower/README.md`), and the upper bound in `rate14/`.
