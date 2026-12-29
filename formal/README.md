# Formal verification in Lean

The goal is a Lean proof of `q*(n) = (√2 + o(1)) √n` for the triangle game (the Maker–Breaker game on
the edges of `K_n` in which Maker wants a triangle and Breaker claims `q` edges per turn).

**Proved so far: Part I of `paper/sqrt2.tex`, Theorem A.** The theorem about the game itself is not
proved in Lean yet. For that, Part II is missing, which carries the result of Part I over to the
board, and so is the lower bound of Chvátal and Erdős.

`part2/finite.pdf` is a draft of a version of Part II (of the shorter proof `simplify/v2/sqrt2.tex`) that
works on one board with a fixed large `n` and takes no limit. It is meant to be easier to formalize. No
part of it is in Lean yet.

## What Theorem A says

Part I replaces the board by a model with finitely many groups of vertices. While Maker plays edges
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

## How the proof is organised

All files are in `TriangleGame/GroupModel/`.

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

`TriangleGame/Game.lean` defines the game on `K_n` for the later parts. It uses the encoding of
[formal-conjectures, problem 778](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/778.lean).
Theorem A does not use this file.

## How to check it

Install Lean with [elan](https://github.com/leanprover/elan). Then, in this folder:

    lake exe cache get
    lake build

The second command checks everything. It takes a few minutes.

There is also an independent check:

    scripts/verify-comparator.sh

It takes about 5 minutes and 4 GB of memory, and it needs `bwrap`, `git` and `python3`. It uses
`lake comparator`, in the same set-up as the
[formal proofs for Erdős problem 778](https://github.com/YeiSimon/erdos-778-variants). `Challenge.lean`
contains only the definitions and the statement; it imports nothing from this library. `Solution.lean`
contains the same statement with the proof. The script tests that the two statements and all definitions
in them agree and that the proof uses only the three standard axioms of Lean (`propext`, `Quot.sound`,
`Classical.choice`). Then three programs check the whole proof, with the parts of Mathlib that it uses:
the kernel of Lean and two kernels written by others, `nanoda` and `con-ron`. All three accept it. The
check fails, as it should, if one changes a constant in the statement or in a definition, or puts `sorry`
in place of the proof.

No program can tell whether the definitions describe the right model. For this, read `Challenge.lean`.

## How the certificate was made

This is not needed to check the proof. The numbers in `Cert/` come from the 99 cases that the paper checks
with a C++ program. `gen/` turns each of them into a list of multipliers that `Check.lean` accepts:

    g++ -O2 -o cells gen/cells.cpp
    ./cells ../pairrule/s1cert_all.txt -1 24 5 8 R cells.R      # for R = 0, …, 7
    python3 gen/certdata.py cells.R data.R.pkl
    python3 gen/emit.py TriangleGame/GroupModel/Cert data.0.pkl … data.7.pkl

`gen/axis.py` finds the multipliers for the six boxes in `AxisNum.lean`.

## Work in progress: Part II of the shorter proof

The folders `TriangleGame/Play`, `TriangleGame/Row` and `TriangleGame/Board` formalize `simplify/v2/sqrt2.tex`, with Part II
in the version of `part2/finite.pdf`. The aim is the theorem `ThresholdTheorem` in `Play/Statements.lean`: `q*(n)/√n → √2`.
Many files still contain `sorry`; `grep -rl sorry TriangleGame` lists them. Nothing in Part I above depends on them.

* `Play`: facts about the game, the lower bound, and the step from a strategy to the threshold.
* `Row`: the theorem on two rows (Part I of the text) for finite probability spaces.
* `Board`: calibration, the strategy, and everything about the board.
