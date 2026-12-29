# Computer step of the paper (Proposition 8 and Appendix A)

- `table.txt`: the 19 lines of multipliers, the same numbers as in the table of the paper.
- `first/check.cpp`: conditions, `M <= y0` for every line, and the covering of the square. `./check ../table.txt` does everything (slow), `./check ../table.txt 5` only line 5,
  `./check ../table.txt 99` only the covering (at once).
- `second/`: independent programs, written from the text of the paper only, without knowledge of the first one. `linear.py`: the conditions in exact arithmetic. `bnb.cpp`: `M <= y0` with four variables (about 10 seconds, `./bnb 1 19`).
  `cover.cpp`: the covering. Run them inside this folder.
- `search/`: how the table was found (linear programming with cutting planes). Not part of the proof.
- `report_part1.md`, `report_part2.md`: referee reports on an earlier version of the paper (`../../v2/`; the texts they read are `../../ref1/sqrt2.tex` and `../../ref2/sqrt2.tex`).
  Their remarks on Part I, Appendix A and the calibration theorem still apply. The other sections of Part II are new. In the table the bounds `y0` of lines 16 to 19 are larger by 0.00025 than in the version that the reports speak about.

Result: both programs confirm all 19 lines and the covering. (`check.cpp` needs up to 27 million boxes for one line.)

Compile with `g++ -O2`, the first program with `g++ -O2 -ffp-contract=off -frounding-math`.
