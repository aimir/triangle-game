# Status of the work in this directory

PROVED (written out)
- `twostate.tex`: q*(n) <= (sqrt(beta0)+o(1)) sqrt n, beta0 = 500000/237177 = 2.10813, i.e. constant 1.452. It uses Lemmas 3-6, 8, 9 of `paper/theorem2.tex`; an error there would affect it. The finite check is by computer, in double precision with margins (not interval arithmetic). Nobody else has checked the proof yet.
- `fluid_claim.tex`, Prop. 1, 2: (D) x_i(A)^2 <= |A| for all sets A implies the local claim at beta = 2; (D) cannot be violated first unless r plays into A at a partner with open threats at r outside A and later plays outside A.

NOT PROVED: sqrt(2); the claim S <= 1, (L), (D).

Limits
- The two-state criterion cannot reach sqrt 2: G(0,1) < 1/2 always. The optimiser suggests its best beta0 is about 2.105 (numerical guess).
- A relaxed version of (D) that keeps only the facts used in Prop. 2 is FALSE (value 1.0024, tiny |A|). The real system does not realise that schedule.

SKETCHED ONLY (argument found, not written out in full; do not cite as proved)
- Family potential: the greedy step also controls polynomially many shrinking edge sets E_i at once (add their potentials to Phi).
- Pair exhaustion: for E = {uy, wy : y in U_u and U_w} the greedy claims are at most (1-|U_u and U_w|/n) n + O(eps n). As a third state variable it gave no numerical gain in the criterion.
CONJECTURE (numerical only, `pl.cpp`): S(u,w) + sqrt|U_u and U_w| <= 1 for the clone kernel flow of `pl.cpp`. `local/CLAIM.md` lists the same functional as false for the local Breaker, so it can at best hold for that other flow.

Files
- `table.txt`: certificate. `certify.cpp`: `certify table.txt 8 0 3 2` (2 s). `verify.py`: `verify.py table.txt 11 k 40`, k = 0..39 (exit code 0 = no undecided pair). `pointcheck.py`: pointwise scan. `make_table.py`, `table_source.npz`, `optimize.py`: how the table was found (not part of the proof).
- `core_check.py`: numerical check of the lemma in `fluid_claim.tex`. `relax.cpp`: search in the relaxed problem (does not find the violation by itself). `threestage.cpp`: that schedule in the real system. `lem_tiny.cpp`: copy of `local/lem.cpp` for tiny masses.
