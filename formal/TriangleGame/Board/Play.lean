module

public import TriangleGame.Play.Breaker
public import TriangleGame.Board.CalibUse
public import TriangleGame.Board.Cst

/-!
# The position on the board during a play

Everything here is a function of the play `P` and the time `t`; it depends only on the turns before `t` (unless the
docstring says something else). The vertices are the elements of `Fin n`, the pairs those of `Sym2 (Fin n)`.
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ}

abbrev Pr (n : ℕ) := Sym2 (Fin n)

/-- The neighbours of `x` in the set `A` of pairs. -/
def Nb (A : Finset (Pr n)) (x : Fin n) : Finset (Fin n) := univ.filter fun y => s(x, y) ∈ A

/-- `N_t(x)`: the Maker neighbours of `x`. -/
def Nt (P : Course (Pr n)) (t : ℕ) (x : Fin n) : Finset (Fin n) := Nb (redAt P t) x

/-- The open pairs of the board at time `t`. -/
def op (P : Course (Pr n)) (t : ℕ) : Finset (Pr n) := opn (Erdos778.boardEdges n) P t

/-- `O_t(x)`: the open partners of `x`. -/
def Ot (P : Course (Pr n)) (t : ℕ) (x : Fin n) : Finset (Fin n) := Nb (op P t) x

/-! ### Threats, levels, `Z` -/

/-- `q S(x,y)` for the position with Maker's pairs `red` and the open pairs `O`. -/
def Sc (red O : Finset (Pr n)) (x y : Fin n) : ℕ := (Nb red x ∩ Nb O y).card + (Nb red y ∩ Nb O x).card

/-- `S_t(x,y)`. -/
noncomputable def St (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : ℝ :=
  Sc (redAt P t) (op P t) x y / K.q n

/-- The level of `x`. -/
noncomputable def lam (K : Cst) (P : Course (Pr n)) (t : ℕ) (x : Fin n) : ℝ := (Nt P t x).card / K.q n

/-- `Z(x,y)` for the position with Maker's pairs `red` and the open pairs `O`. -/
noncomputable def Zg (K : Cst) (red O : Finset (Pr n)) (x y : Fin n) : ℝ :=
  (Sc red O x y : ℝ) / K.q n + max (K.hb ((Nb red x).card / K.q n)) (K.hb ((Nb red y).card / K.q n))

/-- `Z_t(x,y)`. -/
noncomputable def Zt (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : ℝ := Zg K (redAt P t) (op P t) x y

/-- The threats that Maker creates with the pair `e`: the pairs `az` of `O` for which `bz` is Maker's, `e = ab`. -/
def threats (red O : Finset (Pr n)) (e : Pr n) : Finset (Pr n) :=
  O.filter fun e' => ∃ a b z, e = s(a, b) ∧ e' = s(a, z) ∧ s(b, z) ∈ red

/-- The threats of turn `t`. -/
def thr (P : Course (Pr n)) (t : ℕ) : Finset (Pr n) := threats (redAt P t) (op P t) (P t).m

/-! ### Clocks -/

/-- The clock `c_x(t)`. -/
noncomputable def clk (K : Cst) (P : Course (Pr n)) (t : ℕ) (x : Fin n) : ℝ :=
  t / (n * K.q n) + (Nt P t x).card / K.q n + ((n : ℝ) - 1 - (Ot P t x).card) / n

/-- The number of the cell of length `1/R` that contains `c`. The cells are `[0,1/R], (1/R,2/R], …`, with the numbers
`1, 2, …` -/
noncomputable def cellOf (R : ℕ) (c : ℝ) : ℕ := max 1 ⌈R * c⌉₊

/-- The cell of the clock of `x` at time `t`. -/
noncomputable def cl (K : Cst) (R : ℕ) (P : Course (Pr n)) (t : ℕ) (x : Fin n) : ℕ := cellOf R (clk K P t x)

/-- `τ_x(b_i)` at time `T`: `1/(nq)` times the last time `t ≤ T` at which the clock of `x` is at most `i/R`. -/
noncomputable def tauN (K : Cst) (R : ℕ) (P : Course (Pr n)) (T : ℕ) (x : Fin n) (i : ℕ) : ℕ :=
  ((range (T + 1)).filter fun t => cl K R P t x ≤ i).sup id

noncomputable def tau (K : Cst) (R : ℕ) (P : Course (Pr n)) (T : ℕ) (x : Fin n) (i : ℕ) : ℝ :=
  tauN K R P T x i / (n * K.q n)

/-! ### The weighted graph of the free claims -/

/-- The weight `g_s = n / (q f_s)` of the free claims of turn `s`. -/
noncomputable def gs (K : Cst) (P : Course (Pr n)) (s : ℕ) : ℝ := gw n (K.q n) P s

/-- `D̃_t(x,y)`. -/
noncomputable def Dt (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : ℝ :=
  ∑ s ∈ range t, if s(x, y) ∈ (P s).free then gs K P s else 0

/-- `D^{ij}_t(x,y)`. -/
noncomputable def Dij (K : Cst) (R : ℕ) (P : Course (Pr n)) (t i j : ℕ) (x y : Fin n) : ℝ :=
  ∑ s ∈ range t, if s(x, y) ∈ (P s).free ∧ cl K R P s x = i ∧ cl K R P s y = j then gs K P s else 0

/-- `D^{≤i}_t(x,y)`. -/
noncomputable def Dle (K : Cst) (R : ℕ) (P : Course (Pr n)) (t i : ℕ) (x y : Fin n) : ℝ :=
  ∑ s ∈ range t, if s(x, y) ∈ (P s).free ∧ cl K R P s x ≤ i then gs K P s else 0

open Classical in
/-- `H^i_t(x,y)`. -/
noncomputable def Hi (K : Cst) (R : ℕ) (P : Course (Pr n)) (t i : ℕ) (x y : Fin n) : ℝ :=
  if ∃ s < t, s(x, y) ∈ insert (P s).m (P s).cl ∧ cl K R P s x ≤ i then 0 else 1

/-- `Q_t(x,y)`. -/
noncomputable def Qt (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : ℝ :=
  (∑ z, Dt K P t x z * Dt K P t y z) / n

/-- `W_t(x,y) = exp (β_n Q_t(x,y))`. -/
noncomputable def Wt (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) : ℝ := Real.exp (K.βn n * Qt K P t x y)

/-! ### Loads -/

section Loads

variable (n) in
/-- A choice of the vertices that are served in a turn, for the loads `a`: only loads `≥ ℓ`, no larger load is left
out, the sum is at most `Γ`, and if a load `≥ ℓ` is left out, then one more would exceed `Γ`. -/
structure ServeOk (a : Fin n → ℕ) (l : ℕ) (Γ : ℝ) (B : Finset (Fin n)) : Prop where
  ge : ∀ x ∈ B, l ≤ a x
  sum_le : (∑ x ∈ B, (a x : ℝ)) ≤ Γ
  order : ∀ x ∈ B, ∀ y ∉ B, a y ≤ a x
  stop : ∀ y ∉ B, l ≤ a y → ∃ z ∉ B, Γ < ∑ x ∈ B, (a x : ℝ) + a z

open Classical in
/-- The vertices that are served, for the loads `a`. -/
noncomputable def serve (K : Cst) (a : Fin n → ℕ) : Finset (Fin n) :=
  if h : ∃ B, ServeOk n a (elln n) (K.Γ n) B then h.choose else ∅

/-- The loads at the start of step (6), if `L` are the loads at the start of the turn, and Maker's pair `e` and the
pairs `pre` were closed before step (6). -/
def loadMid (L : Fin n → Finset (Fin n)) (e : Pr n) (pre : Finset (Pr n)) (x : Fin n) : Finset (Fin n) :=
  L x ∪ Nb (insert e pre) x

/-- The load of `x` at the start of turn `t`: the `y` for which `xy` was closed since the last service of `x`. The
pairs closed in step (6) are put into the loads after the services. -/
noncomputable def load (K : Cst) (P : Course (Pr n)) : ℕ → Fin n → Finset (Fin n)
  | 0, _ => ∅
  | t + 1, x =>
    (if x ∈ serve K (fun y => (loadMid (load K P t) (P t).m (P t).pre y).card) then ∅
      else loadMid (load K P t) (P t).m (P t).pre x) ∪ Nb ((P t).cl \ (P t).pre) x

/-- The loads at the start of step (6) of turn `t` (depends on Maker's pair and steps (1)-(5) of turn `t`). -/
noncomputable def loadMidAt (K : Cst) (P : Course (Pr n)) (t : ℕ) (x : Fin n) : Finset (Fin n) :=
  loadMid (load K P t) (P t).m (P t).pre x

/-- The vertices that are served in turn `t`. -/
noncomputable def served (K : Cst) (P : Course (Pr n)) (t : ℕ) : Finset (Fin n) :=
  serve K fun x => (loadMidAt K P t x).card

/-- The claims of step (6): for every served `x` the open pairs `xk` with at least `Θ` Maker neighbours of `k` in the
load of `x`. `red` are Maker's pairs after his move, `O` the pairs that are open after step (5). -/
noncomputable def sixClaims (red O : Finset (Pr n)) (B : Finset (Fin n)) (L : Fin n → Finset (Fin n)) :
    Finset (Pr n) :=
  B.biUnion fun x => ((Nb O x).filter fun k => Θn n ≤ ((Nb red k ∩ L x).card : ℝ)).image fun k => s(x, k)

/-- The claims of step (6) of turn `t`. -/
noncomputable def six (K : Cst) (P : Course (Pr n)) (t : ℕ) : Finset (Pr n) :=
  sixClaims (redAt P (t + 1)) (op P t \ insert (P t).m (P t).pre) (served K P t) (loadMidAt K P t)

/-- `O^u_t(x)`: the open partners of `x` together with its load. -/
noncomputable def Ou (K : Cst) (P : Course (Pr n)) (t : ℕ) (x : Fin n) : Finset (Fin n) :=
  Ot P t x ∪ load K P t x

end Loads

end TriangleGame
