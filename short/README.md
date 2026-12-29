# A shorter proof (draft, not complete)

`short.pdf` (`.tex`) is a draft of a proof of q*(n) = (√2 + o(1))·√n on 10 pages. **It is not complete: Lemma 4 is not proved yet.**
Lemma 4 is an inequality in four real variables. It has only been tested numerically.

The theorem itself does not depend on this draft. The complete proof is `paper/sqrt2.pdf`, and the proof in Lean is in `formal/`.

The draft combines the two known proofs. Its structure is the one of Peter Graham's proof
([doi:10.5281/zenodo.25735000](https://doi.org/10.5281/zenodo.25735000)); the paragraph "Sources" in the introduction says what comes from where and what is new.

**Status.** Written by AI agents, not checked by a person, not in Lean. Two AI referees that had not written it read the first version
(one Sections 3 to 5, the other one Sections 1 and 2) and found no serious error apart from the open Lemma 4. Their corrections are made. Section 2 was
simplified after that (sets of leaves in place of weights), and nobody has refereed the new version yet.

`check/` has the numerical tests (Python with numpy; they are not proofs):

- `lemmas.py`: Lemmas 3 and 4 on random points; output in `lemmas.log`
- `stars.py`: the inequalities of Section 2 on random small examples; output in `stars.log`
