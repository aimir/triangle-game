# Computer step of the paper (Proposition 8 and Appendix A)

- `table.txt`: the 19 lines of multipliers, the same numbers as in the table of the paper.
- `first/check.cpp`: conditions, `M <= y0` for every line, and the covering of the square. `./check ../table.txt` does everything (slow: hundreds of millions of boxes), `./check ../table.txt 5` only line 5,
  `./check ../table.txt 99` only the covering (at once).
- `second/`: independent programs, written from the text of the paper only, without knowledge of the first one. `linear.py`: the conditions in exact arithmetic. `bnb.cpp`: `M <= y0` with four variables (about 10 seconds, `./bnb 1 19`).
  `cover.cpp`: the covering. Run them inside this folder.
- `search/`: how the table was found (linear programming with cutting planes). Not part of the proof.
- `report_part1.md`, `report_part2.md`: the referee reports.
  They refer to an earlier wording (`../../ref1/sqrt2.tex`). There the functions `p', f'` were called `q, g`, and in Part II the measures `P^f, P^1, P^2` were called `E, A, B`.

Compile with `g++ -O2`, the first program with `g++ -O2 -ffp-contract=off -frounding-math`.
