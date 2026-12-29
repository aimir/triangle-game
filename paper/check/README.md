# Computer step of the paper (Proposition 8 and Appendix A)

- `table.txt`: the 19 lines of multipliers, the same numbers as in the table of the paper.
- `first/check.cpp`: conditions, `M <= y0` for every line, and the covering of the square. `./check ../table.txt` does everything (slow), `./check ../table.txt 5` only line 5,
  `./check ../table.txt 99` only the covering (at once).
- `second/`: independent programs, written from the text of the paper only, without knowledge of the first one. `linear.py`: the conditions in exact arithmetic. `bnb.cpp`: `M <= y0` with four variables (about 10 seconds, `./bnb 1 19`).
  `cover.cpp`: the covering. Run them inside this folder.
- `search/`: how the table was found (linear programming with cutting planes). Not part of the proof.
- Referee reports, all by AI agents that had not taken part in writing the text:
  - `report_sections_2_to_10.md` (with Appendix A) and `report_sections_11_to_15.md`. They read `../../simplify/ref3/sqrt2.tex`.
  - `report_last.md`: check of all corrections, and one reading of the whole paper. It read `../../simplify/ref4/sqrt2.tex`. After it only its small corrections were made, and Lemma 14 is now stated for sets instead of functions.
  - `report_part1.md`, `report_part2.md`: on an earlier version, `../../simplify/v2/` (they read `../../simplify/ref1/sqrt2.tex` and `../../simplify/ref2/sqrt2.tex`). The remarks on Part I, Appendix A and the calibration theorem still apply; the other sections of Part II are new.
    In the table the bounds `y0` of lines 16 to 19 are now larger by 0.00025 than in the version that these two reports speak about.

Result: both programs confirm all 19 lines and the covering. (`check.cpp` needs up to 27 million boxes for one line.)

Compile with `g++ -O2`, the first program with `g++ -O2 -ffp-contract=off -frounding-math`.
