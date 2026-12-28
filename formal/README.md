# Formal verification in Lean

The goal is a Lean proof of `q*(n) = (√2 + o(1)) √n` for the triangle game (Erdős problem 778,
the Maker–Breaker version with bias `q`).

**Nothing in this folder is a finished theorem yet.** The work so far follows Part I of
`paper/sqrt2.tex` as it stood at commit `e57b76e`: the group model with the pair rule. It was
stopped on 28 December 2026, because a simpler proof is being written that replaces this Part I. What
is here is complete Lean code without `sorry` and without extra axioms, but the last steps that would
join it into Theorem A are missing.

## What is proved

The files are in `TriangleGame/`. They are listed in the order in which they build on each other.

`Game.lean` defines the game on the edges of `K_n`. It uses the encoding of
[formal-conjectures, problem 778](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/778.lean).
This file does not depend on Part I.

`GroupModel/Defs.lean` defines the group model and states Theorem A (`PairRuleTheorem`). This is only
a statement.

`Calc.lean`, `Basic.lean`, `Eta.lean`, `Rows.lean`, `Pay.lean` and `Dual.lean` in `GroupModel/`
contain the analysis. The paper integrates over the levels of a group. Here everything is a derivative
in time, so that no change of variables is needed. The end of this chain is `Core.row_bound` in
`Dual.lean`: every choice of multipliers gives an upper bound for the threats of one row.

`Check.lean` is a program that tests given multipliers with whole numbers only. The files
`Sound1.lean` to `Sound4.lean` prove that a positive answer of this program for one cell gives the
inequality that is needed for this cell (`trOk_sound`).

## The numbers

The paper checks 99 cases with a C++ program. `gen/` produces for each of these cases a list of
multipliers that the program in `Check.lean` accepts:

    g++ -O2 -o cells gen/cells.cpp
    ./cells ../pairrule/s1cert_all.txt -1 24 5 8 R cells.R      # for R = 0, …, 7
    python3 gen/certdata.py cells.R data.R.pkl
    python3 gen/emit.py data.R.pkl OUTDIR

This writes 99 Lean files. In each of them the kernel of Lean runs the check (`decide +kernel`, not
`native_decide`). On 28 December 2026 it accepted all 99. These files are not in the repository, and
no theorem uses them yet.

## What is missing for Theorem A in this form

- The conclusion from the cells of one case to the inequality of this case, and the test that the
  bound of the case is below 1.
- The error terms `ν` and `κ` of the row bound from the numbers in the certificate.
- The case near the axes, where one level is at most 1/256.
- The proof that the 99 cases cover everything, and the step from "as long as the bound holds" to
  "always".
- The passage from `β = 2` with masses of sum below 1 to all `β > 2`.

## How to run it

Install Lean with [elan](https://github.com/leanprover/elan). Then, in this folder:

    lake exe cache get
    lake build
