# Formal verification in Lean

This folder contains a Lean proof of `q*(n) = (√2 + o(1)) √n` for the triangle game. In this game two players claim
edges of `K_n`. Maker claims one edge per turn, moves first and wants a triangle. Breaker claims `q` edges per turn, and
`q*(n)` is the least `q` with which he can prevent the triangle.

The theorem is `TriangleGame.triangle_game_threshold`:

1. For every `ε > 0` and all large `n`, Breaker wins if `q ≥ (√2 + ε) √n`.
2. Maker wins if `n ≥ 4` and `q < √(2n - 2) - 3/2` (the bound of Chvátal and Erdős).
3. So `q*(n) / √n` tends to `√2`.

There is a second theorem, `TriangleGame.triangle_game_gap`: **`q*(n) - √(2n)` tends to infinity.** So for every constant `A` and all large
`n` Maker still wins with `q = √(2n) + A`, and no upper bound `√(2n) + O(1)` is possible. See the section "The gap" below.

If you only want to know what is proved, read `ChallengeGame.lean` and `ChallengeGap.lean`. They have the definition of the game and these statements,
and they need only Mathlib. The game is encoded as in
[formal-conjectures, problem 778](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/778.lean).

The proof here belongs to the work of Amir Sarid. Peter Graham proved the same theorem independently, also with a proof in Lean
([doi:10.5281/zenodo.25735000](https://doi.org/10.5281/zenodo.25735000)). Sarid's proof was pushed to
GitHub before Graham's first appeared in its public repository; `TIMELINE.md` in the main folder gives the times and shows how to check them.
`formalization.yaml` has the authors, sources and limits of this project in the form that the
[Palomar registry](https://palomar-registry.org) asks for.

## Which text is formalized

The proof is a version of `paper/sqrt2.tex`. It was started from the earlier draft `simplify/v2/sqrt2.tex`, with Part II as
in `part2/finite.pdf`, which works on one board with a fixed large `n` and takes no limit. The paper has adopted this and
has then simplified a few steps further, for example steps (3) and (6) of Breaker's strategy. The Lean proof still has
the older form of these steps. This makes no difference for the theorem. `part2/notes.md` lists the differences, and some
arguments that became shorter in Lean.

## How the proof goes, and where to find it

Breaker answers every threat and spends his remaining claims so that, up to a small error, they look like Maker's own
edges. The calibration theorem says that such a choice is possible for all the statistics that the proof needs. A vertex
then sees a sequence of plays that can be described by a *row*: a function on a probability space for each level. Threats
between two vertices are an inner product of two rows, and the theorem on two rows says that this product stays below 1.

- `TriangleGame/Play/`: the game itself. `Breaker.lean` shows that it is enough to give a strategy that may remember the
  whole play, and that additional claims never hurt Breaker. `Lower.lean` is the lower bound. `Final.lean` and
  `Threshold.lean` put the two bounds together.
- `TriangleGame/Row/`: the theorem on two rows, `Row.rowTheorem` in `Main.lean`. `Defs.lean` has the definition of a row,
  `Facts.lean` the four facts about one row, `Sum*.lean` their sum with the multipliers of the table in `Kind.lean`. The
  part that needs a computer is in the files `Cert*.lean`: 1,640 cells for the 19 lines of the table, and 1,423 squares
  that show that the lines cover all pairs of levels. All numbers are rational and the kernel of Lean checks them.
- `TriangleGame/Board/`: everything on the board. `Turn.lean`, `Play.lean`, `Core.lean` and `Flags.lean` define plays and
  the six steps of the strategy.

| Part of the proof | Files in `Board/` |
|---|---|
| Calibration theorem | `Calibration`, `CalibUse`, `TestFam50` |
| Error terms, levels, loads | `Err*`, `PosBasic`, `Sets*`, `Loads*` |
| The strategy exists | `Strat*` |
| Fast partners and flags | `Fast*` |
| Neighbourhoods and balances for most vertices | `Nbh*`, `Bulk*` |
| Pair inequality | `Pair*` |
| Classes of vertices | `FK`, `Classes*` |
| The last two windows | `Last*` |
| Threats from the table of averages | `Sup*` |
| The averages form a system | `System`, `SysFor*` |
| From a system to two rows | `Rep*` |
| Conclusion | `End*` |

## How to check it

Install Lean with [elan](https://github.com/leanprover/elan). Then, in this folder:

    lake exe cache get
    lake build

The second command checks everything. It takes about 7 minutes on four cores and needs about
8 GB of memory.

There is also an independent check:

    scripts/verify-comparator.sh comparator-game.json

It needs `bwrap`, `git` and `python3`. It uses `lake comparator`, in the same set-up as the
[formal proofs for Erdős problem 778](https://github.com/YeiSimon/erdos-778-variants). `ChallengeGame.lean` contains only
the definitions and the statement; it imports nothing from this library. `SolutionGame.lean` contains the same statement
with the proof. The script tests that the two statements and all definitions in them agree and that the proof uses only
the three standard axioms of Lean (`propext`, `Quot.sound`, `Classical.choice`). Then three programs check the whole
proof, with the parts of Mathlib that it uses: the kernel of Lean and two kernels written by others, `nanoda` and
`con-ron`. All three accept it. The check takes about 10 minutes and 4 GB of memory. We also tested that it fails if one
changes the constant in the statement, lets Maker claim two edges per turn, or puts `sorry` in place of the upper bound.

No program can tell whether the definitions describe the right game. For this, a person has to read `ChallengeGame.lean`. The
files in this folder were written by AI agents.

The certificate for the table was found by the programs in `gen/rows`; the comment at the top of `search.cpp` says how to
run them. They are not needed to check the proof.

## The gap

The folder `TriangleGame/Lead/` proves that `q*(n) - √(2n)` tends to infinity. It needs only the definitions of the game, not the proof of the threshold.
`BLUEPRINT.md` in that folder explains the proof on two pages. In short: Maker can force a vertex at which Breaker is `A q` claims behind, for every
constant `A`, after a small number of turns; and then he plays a star there. The theorem is Theorem 1 of `lower/lower2.pdf`, but the way to the large lead is different and shorter here.

- `Force.lean`: positions, and what Maker can force; the connection with the definition of the game.
- `Star.lean`: the star that starts with a lead.
- `Count.lean`, `Levels.lean`: how Maker gets the lead.
- `Main.lean`: the theorem.

To build only this part: `lake build TriangleGame.Lead.Main` (about one minute after `lake exe cache get`). The independent check is

    scripts/verify-comparator.sh comparator-gap.json

with `ChallengeGap.lean` and `SolutionGap.lean`. All three kernels accept it (about one minute), and the check fails if one changes the constant in the statement.

## The logarithmic lower bound

`TriangleGame/Lead/LogBound.lean` proves more than the last section: there is a constant `C` such that `q*(n) ≥ √(2n) + ln(n)/250 - C` for all `n ≥ 1`
(`qStar_ge_sqrt_add_log`). So the error term is at least of order `ln n`. The idea is the one of `lower/lower3.pdf` (three pages). `LOG_BLUEPRINT.md` explains
the Lean proof and says where it differs from the paper.

- `Ladder.lean`: the star with an exceptional set, one step of the ladder, all steps.
- `LogBound.lean`: the numbers and the theorem.

It uses `Force.lean`, `Star.lean` and some lemmas of the other files. To build only this part: `lake build TriangleGame.Lead.LogBound`. The independent check is

    scripts/verify-comparator.sh comparator-log.json

with `ChallengeLog.lean` and `SolutionLog.lean`. All three kernels accept it.

## Theorem A of the longer proof

The folder `TriangleGame/GroupModel/` belongs to the first, longer proof (`paper/sqrt2_long.tex`). It contains Theorem A, the
main result of Part I there. The proof above uses only the approximation of the logarithm from this folder (`Check.lean`
and `Sound1.lean`).

Part I of the longer proof replaces the board by a model with finitely many groups of vertices. While Maker plays edges
between two groups, Breaker answers all threats and spends the rest of his claims between the same two
groups. This is the pair rule. The number `S_ab` is the share of Breaker's claims that he would need
to answer a move of Maker between the groups `a` and `b`; he survives as long as it stays below 1.

Theorem A says: if `β = q²/n` is larger than 2, then `1 - S_ab` never falls below a positive number that
depends only on `β`. It does not matter how many groups there are, how large they are, and how Maker
plays. In Lean this is `TriangleGame.GroupModel.pairRule` in `TriangleGame/GroupModel/PairRule.lean`.
The statement and all definitions that it needs are on two pages in `Challenge.lean`.

A play of the model is described by its properties (structure `IsPlay`): two matrices that depend
continuously on time and follow the rules at all but finitely many times. The theorem holds for every
such play. It does not claim that there is a play for every plan of Maker; the paper takes that for
granted, too. `Example.lean` shows that the definition is not empty: it writes down a play with one group
and proves that it follows the rules.

### How its proof is organised

- `Defs.lean` has the model and the statement.
- `Calc.lean`, `Basic.lean`, `Eta.lean`, `Rows.lean`, `Pay.lean` and `Dual.lean` contain the analysis.
  The paper integrates over the levels of a group. Here everything is a derivative in time, so no
  change of variables is needed. The result is `Core.row_bound`: every choice of multipliers gives an
  upper bound for the threats in one row.
- `Check.lean` is a program that tests given multipliers with whole numbers only. `Sound1.lean` to
  `Sound5.lean` and `Leaf.lean` prove that a positive answer of this program gives the inequality on a
  whole square of the two levels.
- `Cert/` contains the multipliers for 99 squares, about 3.5 MB, written by the programs in `gen/`. The
  kernel of Lean runs the check for each square (`decide +kernel`, not `native_decide`). `Quad.lean` has
  the squares that need no computer, and `Cert/Tree.lean` puts all of them together.
- `Axis.lean`, `AxisNum.lean` and `AxisMain.lean` treat the case that one level is almost 0 or the other
  almost 1. The paper needs 320,000 small boxes on a computer for this lemma. Here six boxes are enough,
  because every square root is replaced by a bound with a free multiplier.
- `Main.lean` has the step from "as long as the bound holds" to "always", and the step from `β = 2` to all
  `β > 2`.

### How to check it

`lake build` also checks this part. The independent check is `scripts/verify-comparator.sh` without an argument. It uses
`Challenge.lean` and `Solution.lean`, takes about 5 minutes and 4 GB of memory, and all three kernels accept the proof. It fails, as it
should, if one changes a constant in the statement or in a definition, or puts `sorry` in place of the proof.

### How its certificate was made

This is not needed to check the proof. The numbers in `Cert/` come from the 99 cases that the paper checks
with a C++ program. `gen/` turns each of them into a list of multipliers that `Check.lean` accepts:

    g++ -O2 -o cells gen/cells.cpp
    ./cells ../pairrule/s1cert_all.txt -1 24 5 8 R cells.R      # for R = 0, …, 7
    python3 gen/certdata.py cells.R data.R.pkl
    python3 gen/emit.py TriangleGame/GroupModel/Cert data.0.pkl … data.7.pkl

`gen/axis.py` finds the multipliers for the six boxes in `AxisNum.lean`.
