# A shorter proof (draft)

`short.pdf` (`.tex`) is a draft of a proof of q*(n) = (√2 + o(1))·√n on 13 pages. One step, the inequality of Lemma 4, is proved partly by hand and
partly by a computer check that takes about a second.

The draft combines the two known proofs. Its structure is the one of Peter Graham's proof
([doi:10.5281/zenodo.25735000](https://doi.org/10.5281/zenodo.25735000)); the paragraph "Sources" in the introduction says what comes from where and what is new.
The main proof of this repository is `paper/sqrt2.pdf`, and the proof in Lean is in `formal/`. Neither of them depends on this draft.

**Status.** Written by AI agents, not checked by a person, not in Lean. Two AI referees that had not written it read the first version
(one Sections 3 to 5, the other one Sections 1 and 2) and found no serious error; at that time Lemma 4 was not proved. Their corrections are made. After that
Section 2 was simplified and the proof of Lemma 4 was added. Nobody has refereed these parts yet.

## The computer check of Lemma 4 (`lemma4/`)

The appendix reduces Lemma 4 to two inequalities (A) and (B) on boxes with four and three parameters. Python 3 with numpy; the second program also needs mpmath, and the third one also sympy.

- `python3 ia_check.py`: the check. Interval arithmetic with outward rounding (`iv.py`), (A) in `ia_A.py`, (B) in `ia_B2.py`. The boxes are bisected until every one of them is
  verified (279,741 boxes, one second). Output in `ia_check.log`
- `python3 ia_mpmath_crosscheck.py 1000 full`: verifies the same boxes again with the interval arithmetic of mpmath, with formulas typed in again, and checks that the boxes fill the
  whole region (20 seconds). Output in `ia_mpmath_crosscheck.log`
- `python3 check.py`: tests all formulas of the appendix, also those that are proved by hand, on random points (10 seconds; this is a test, not a proof). Output in `check.log`

## Other tests (`check/`)

- `lemma3.py`: Lemma 3 on random points; output in `lemma3.log`
- `stars.py`: the inequalities of Section 2 on random small examples; output in `stars.log`
