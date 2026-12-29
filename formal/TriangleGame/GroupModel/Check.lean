module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Cast.Order.Basic

/-!
# The certificate checker

A program on natural numbers that the Lean kernel can run quickly. All reals are represented by natural
numbers in the unit `1 / U`, `U = 10^12`; roundings go to the safe side. Everything is written with the
functions `Nat.add`, `Nat.mul`, ... that the kernel evaluates with its fast arithmetic, and with plain
recursors, so that `decide +kernel` works. Nothing is claimed here; the meaning of the program is proved
in `Sound.lean`.
-/

@[expose] public section

namespace TriangleGame.GroupModel.Chk

noncomputable section

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div

/-- Lower bound for `U ln (a / b)`, `a ≥ b > 0`: with `d = 2^e b ≤ a` it is `e ln 2 + 2 artanh t`,
`t = (a - d) / (a + d)`, by the first terms of the series of `artanh`. -/
def lnl (a b : ℕ) : ℕ :=
  (fun e ↦ (fun d ↦ (fun t ↦ (fun u ↦
    e *ₙ 693147180300 +ₙ 2 *ₙ t *ₙ
      (1000000000000 +ₙ u *ₙ (333333333333 +ₙ u *ₙ (200000000000 +ₙ u *ₙ (142857142857 +ₙ
      u *ₙ (111111111111 +ₙ u *ₙ (90909090909 +ₙ u *ₙ (76923076923 +ₙ u *ₙ (66666666666 +ₙ
      u *ₙ 58823529411 /ₙ 1000000000000) /ₙ 1000000000000) /ₙ 1000000000000) /ₙ 1000000000000)
      /ₙ 1000000000000) /ₙ 1000000000000) /ₙ 1000000000000) /ₙ 1000000000000) /ₙ 1000000000000)
    (t *ₙ t /ₙ 1000000000000))
    ((a -ₙ d) *ₙ 1000000000000 /ₙ (a +ₙ d)))
    (b *ₙ Nat.pow 2 e))
    (Nat.log2 (a /ₙ b))

/-- Upper bound for `U ∫_0^1 (a - b / z)⁺ dz = U (a - b - b ln (a / b))`. -/
def ent (a b : ℕ) : ℕ :=
  cond (Nat.ble a b) 0 ((a -ₙ b) -ₙ b *ₙ lnl a b /ₙ 1000000000000)

/-- A chain of lines `z ↦ a z - b`, the last one first. -/
inductive Stk
  | nil : Stk
  | cons (a b : ℕ) (t : Stk) : Stk

/-- First coefficient of the last line of the chain. -/
def Stk.ta (s : Stk) : ℕ := Stk.rec 0 (fun a _ _ _ ↦ a) s
/-- Second coefficient of the last line of the chain. -/
def Stk.tb (s : Stk) : ℕ := Stk.rec 0 (fun _ b _ _ ↦ b) s

/-- Add a line to the chain and remove the lines that it makes superfluous. -/
def push (a b : ℕ) (s : Stk) : Stk :=
  Stk.rec (.cons a b .nil) (fun a₁ b₁ t ih ↦
    cond (Nat.ble ((b -ₙ b₁) *ₙ (a₁ -ₙ t.ta)) ((b₁ -ₙ t.tb) *ₙ (a -ₙ a₁))) ih
      (.cons a b (.cons a₁ b₁ t))) s

/-- `(α, ℓ, γ)` for the classes, ordered by `α`. -/
inductive Lines
  | nil : Lines
  | cons (α l g : ℕ) (t : Lines) : Lines

/-- The chain of the lines `(α - w) z - (ℓ + σ + q γ)`. -/
def hull (w q σ : ℕ) (L : Lines) : Stk → Stk :=
  Lines.rec (fun s ↦ s) (fun α l g _ ih s ↦ ih
    (cond (Nat.ble (α -ₙ w) (l +ₙ σ +ₙ q *ₙ g /ₙ 1000000000000)) s
      (push (α -ₙ w) (l +ₙ σ +ₙ q *ₙ g /ₙ 1000000000000) s))) L

/-- Sum of `ent` over the chain. -/
def area (s : Stk) : ℕ := Stk.rec 0 (fun a b t ih ↦ ent (a -ₙ t.ta) (b -ₙ t.tb) +ₙ ih) s

/-- Upper bound for `W`; `kw` is a lower bound for `2 κ ω`. -/
def wBound (kw : ℕ) (L : Lines) (w q σ : ℕ) : ℕ :=
  w +ₙ (σ *ₙ σ /ₙ kw +ₙ 1) +ₙ area (hull w q σ L .nil)

/-- Pairs `(K + B, 2ρ)` for the relevant corners of the admissible set; `B = 10000`. -/
inductive Crn
  | nil : Crn
  | cons (k r : ℕ) (t : Crn) : Crn

/-- `K + B - 2ρw ≤ s` for all corners. -/
def cornersOk (w s : ℕ) (c : Crn) : Bool :=
  Crn.rec true (fun k r _ ih ↦ (Nat.ble k (s +ₙ r *ₙ w /ₙ 1000000000000)).and ih) c

/-- A subdivision of the quadrant of the `(p, q)`, with multipliers for each cell. -/
inductive Tr
  | lf (w w' s₁ s₂ s₁' s₂' sa sb A : ℕ) : Tr
  | sp (m : ℕ) (l r : Tr) : Tr
  | sq (m : ℕ) (l r : Tr) : Tr

/-- A class of one of the two rows: class borders `lo ≤ hi`, the multipliers `α, ℓ, γ`, upper bounds
`tlo`, `thi` for `z + γ ln (1/z)` at the borders, and the corners. -/
structure Side where
  lo : ℕ
  hi : ℕ
  al : ℕ
  el : ℕ
  ga : ℕ
  tlo : ℕ
  thi : ℕ
  crn : Crn

/-- One border: `W + q (T + s) - w f + B ≤ A` (`s` and `A` carry the offset `B`). -/
def borderOk (W q w f T s A : ℕ) : Bool :=
  Nat.ble (1000000000000 *ₙ (W +ₙ 10000000000000000) +ₙ q *ₙ (T +ₙ s))
    (1000000000000 *ₙ A +ₙ q *ₙ 10000000000000000 +ₙ w *ₙ f)

/-- One of the two halves of the check of a cell. `q₂ = 0` stands for `∞`; `n` is `ℓ^N`. -/
def halfOk (kw n : ℕ) (L : Lines) (w s₁ s₂ q₁ q₂ : ℕ) (o : Side) (s A : ℕ) : Bool :=
  (Nat.ble s₁ n).and ((Nat.ble s₂ n).and
  (((fun W ↦ (borderOk W q₁ w o.lo o.tlo s A).and (borderOk W q₁ w o.hi o.thi s A))
    (wBound kw L w q₁ s₁)).and
  (cond (Nat.beq q₂ 0)
    ((Nat.ble (o.tlo +ₙ s) 10000000000000000).and (Nat.ble (o.thi +ₙ s) 10000000000000000))
    ((fun W ↦ (borderOk W q₂ w o.lo o.tlo s A).and (borderOk W q₂ w o.hi o.thi s A))
      (wBound kw L w q₂ s₂)))))

/-- The check of a subdivision, for the class with the side data `ca` (row `a`: the class of `g`) and
`cb` (row `b`: the class of `f`). `y` is `y₀` with the offset `2B`. -/
def trOk (kwa na kwb nb : ℕ) (La Lb : Lines) (ca cb : Side) (y : ℕ) (t : Tr) :
    ℕ → ℕ → ℕ → ℕ → Bool :=
  Tr.rec (fun w w' s₁ s₂ s₁' s₂' sa sb A p₁ p₂ q₁ q₂ ↦
      (cornersOk w sa ca.crn).and ((cornersOk w' sb cb.crn).and ((Nat.ble A y).and
        ((halfOk kwa na La w s₁ s₂ q₁ q₂ cb sb A).and
          (halfOk kwb nb Lb w' s₁' s₂' p₁ p₂ ca sa (y -ₙ A))))))
    (fun m _ _ il ir p₁ p₂ q₁ q₂ ↦ (il p₁ m q₁ q₂).and (ir m p₂ q₁ q₂))
    (fun m _ _ il ir p₁ p₂ q₁ q₂ ↦ (il p₁ p₂ q₁ m).and (ir p₁ p₂ m q₂)) t

/-- The checks for one class `ca` of row `a` and all classes of row `b`. -/
def rowOk (kwa na kwb nb : ℕ) (La Lb : Lines) (ca : Side) (y : ℕ) (cbs : List Side) : List Tr → Bool :=
  List.rec (fun _ ↦ true) (fun cb _ ih ts ↦ List.rec false (fun t u _ ↦
    (trOk kwa na kwb nb La Lb ca cb y t 0 0 0 0).and (ih u)) ts) cbs

/-- The checks for all pairs of classes. -/
def cellsOk (kwa na kwb nb : ℕ) (La Lb : Lines) (y : ℕ) (cbs cas : List Side) : List (List Tr) → Bool :=
  List.rec (fun _ ↦ true) (fun ca _ ih ts ↦ List.rec false (fun t u _ ↦
    (rowOk kwa na kwb nb La Lb ca y cbs t).and (ih u)) ts) cas

/-! ### The data of a leaf -/

/-- The multipliers of one row: `η_a = eP - eN`, `σ_a = sP - sN`, `ω = w`, `ℓ^N = n`; `kw` is a lower
bound for `2 κ ω`, `x` an upper bound for the level, `lines` the lines ordered by `α`. -/
structure RowN where
  eP : ℕ
  eN : ℕ
  sP : ℕ
  sN : ℕ
  w : ℕ
  n : ℕ
  kw : ℕ
  x : ℕ
  lines : Lines
  sides : List Side

/-- Upper bound for `U ln (U / z)`, `0 < z ≤ U`. -/
def lnU (z : ℕ) : ℕ :=
  (fun e ↦ e *ₙ 693147180800 -ₙ lnl (z *ₙ Nat.pow 2 e) 1000000000000)
    (Nat.log2 (1000000000000 /ₙ z) +ₙ 1)

/-- `(α, ℓ, γ)` is one of the lines. -/
def memLines (α l g : ℕ) (L : Lines) : Bool :=
  Lines.rec false (fun α' l' g' _ ih ↦
    ((Nat.beq α α').and ((Nat.beq l l').and (Nat.beq g g'))).or ih) L

/-- The lines are ordered by `α`, starting from `α₀`. -/
def sortedLines (L : Lines) : ℕ → Bool :=
  Lines.rec (fun _ ↦ true) (fun α _ _ _ ih α₀ ↦ (Nat.ble α₀ α).and (ih α)) L

/-- The corner with `K + B ≤ (num - den) / U`, `2ρ = r` is dominated by one of the list. -/
def domOk (num den r : ℕ) (c : Crn) : Bool :=
  Crn.rec false (fun k r' _ ih ↦
    ((Nat.ble num (den +ₙ k *ₙ 1000000000000)).and (Nat.ble r' r)).or ih) c

/-- The corners `(t, 0, ρ)` and `(t, t, ρ)`. -/
def twoOk (R : RowN) (ν : ℕ) (c : Side) (t ρ : ℕ) : Bool :=
  (fun base den ↦
    (domOk (2 *ₙ R.w *ₙ t +ₙ base +ₙ 2 *ₙ ρ *ₙ c.al) den (2 *ₙ ρ) c.crn).and
    (domOk (base +ₙ 2 *ₙ (t +ₙ ρ) *ₙ c.al) den (2 *ₙ ρ) c.crn))
  ((2 *ₙ c.el +ₙ R.eN +ₙ 10000000000000000) *ₙ 1000000000000 +ₙ 2 *ₙ ν *ₙ R.n +ₙ R.sN *ₙ t)
  (R.eP *ₙ 1000000000000 +ₙ R.sP *ₙ t +ₙ 2 *ₙ 1000000000000 *ₙ c.al)

/-- The corners at the right end of a piece `[u, v]` on which `η (min t (1-t))` is linear, with values
`ru`, `rv` at the ends; the piece is cut at `x`. -/
def pieceOk (R : RowN) (ν : ℕ) (c : Side) (u ru v rv : ℕ) : Bool :=
  cond (Nat.ble R.x u) true (cond (Nat.ble v R.x) (twoOk R ν c v rv)
    (twoOk R ν c R.x ((ru *ₙ (v -ₙ R.x) +ₙ rv *ₙ (R.x -ₙ u)) /ₙ (v -ₙ u))))

/-- All corners of the admissible set are dominated by the list of the class. -/
def allCorners (R : RowN) (ν : ℕ) (c : Side) : Bool :=
  (domOk (2 *ₙ R.w *ₙ R.x +ₙ ((2 *ₙ c.el +ₙ R.eN +ₙ 10000000000000000) *ₙ 1000000000000 +ₙ
      2 *ₙ ν *ₙ R.n +ₙ R.sN *ₙ R.x)) (R.eP *ₙ 1000000000000 +ₙ R.sP *ₙ R.x) 2000000000000 c.crn).and
  ((domOk ((2 *ₙ c.el +ₙ R.eN +ₙ 10000000000000000) *ₙ 1000000000000 +ₙ 2 *ₙ ν *ₙ R.n)
      (R.eP *ₙ 1000000000000) 2000000000000 c.crn).and
  ((domOk ((2 *ₙ c.el +ₙ R.eN +ₙ 10000000000000000) *ₙ 1000000000000 +ₙ 2 *ₙ ν *ₙ R.n +ₙ
      R.sN *ₙ R.x) (R.eP *ₙ 1000000000000 +ₙ R.sP *ₙ R.x) (2 *ₙ (1000000000000 -ₙ R.x)) c.crn).and
  ((twoOk R ν c 0 0).and
  ((pieceOk R ν c 0 0 10000000000 3600000000).and
  ((pieceOk R ν c 10000000000 3600000000 50000000000 23500000000).and
  ((pieceOk R ν c 50000000000 23500000000 100000000000 50000000000).and
  ((pieceOk R ν c 100000000000 50000000000 150000000000 70000000000).and
  ((pieceOk R ν c 150000000000 70000000000 200000000000 85000000000).and
  ((pieceOk R ν c 200000000000 85000000000 800000000000 85000000000).and
  ((pieceOk R ν c 800000000000 85000000000 850000000000 70000000000).and
  ((pieceOk R ν c 850000000000 70000000000 900000000000 50000000000).and
  ((pieceOk R ν c 900000000000 50000000000 950000000000 23500000000).and
  ((pieceOk R ν c 950000000000 23500000000 990000000000 3600000000).and
  (pieceOk R ν c 990000000000 3600000000 1000000000000 0))))))))))))))

/-- The checks for one class. -/
def sideOk (R : RowN) (ν : ℕ) (c : Side) : Bool :=
  (memLines c.al c.el c.ga R.lines).and
  ((cond (Nat.beq c.lo 0) (Nat.beq c.ga 0)
    (Nat.ble (c.lo +ₙ c.ga *ₙ lnU c.lo /ₙ 1000000000000 +ₙ 1) c.tlo)).and
  ((Nat.ble (c.hi +ₙ c.ga *ₙ lnU c.hi /ₙ 1000000000000 +ₙ 1) c.thi).and
  (allCorners R ν c)))

/-- The classes cover `[0, top]`, and each passes its checks. -/
def sidesOk (R : RowN) (ν : ℕ) (cs : List Side) : ℕ → Bool :=
  List.rec (fun top ↦ Nat.beq top 0) (fun c _ ih top ↦
    (Nat.beq c.hi top).and ((Nat.blt c.lo c.hi).and ((sideOk R ν c).and (ih c.lo)))) cs

/-- One piece `[e₀, e₁]` of the integral that defines `ν`; `v₀, v₁` are the values of `η`. -/
def nuPiece (r e₀ e₁ v₀ v₁ : ℕ) : ℕ :=
  cond (Nat.ble v₁ r) ((e₁ -ₙ e₀) *ₙ (2 *ₙ r -ₙ (v₀ +ₙ v₁)) /ₙ (2 *ₙ r) +ₙ 1)
    (cond (Nat.ble v₀ r) ((r -ₙ v₀) *ₙ (r -ₙ v₀) *ₙ (e₁ -ₙ e₀) /ₙ (2 *ₙ r *ₙ (v₁ -ₙ v₀)) +ₙ 1) 0)

/-- `ν` is large enough for `r`. -/
def nuOk (r ν : ℕ) : Bool :=
  (Nat.ble 1 r).and ((Nat.ble r 85000000000).and (Nat.ble
    (2 *ₙ (nuPiece r 0 10000000000 0 3600000000 +ₙ
      nuPiece r 10000000000 50000000000 3600000000 23500000000 +ₙ
      nuPiece r 50000000000 100000000000 23500000000 50000000000 +ₙ
      nuPiece r 100000000000 150000000000 50000000000 70000000000 +ₙ
      nuPiece r 150000000000 200000000000 70000000000 85000000000)) ν))

/-- The checks of the multipliers of one row. -/
def rowDataOk (r ν : ℕ) (R : RowN) : Bool :=
  (Nat.ble 1 R.kw).and ((Nat.ble (R.kw *ₙ 65536 *ₙ 1000000000000) (2 *ₙ r *ₙ 65535 *ₙ R.w)).and
  ((Nat.ble R.x 1000000000000).and ((sortedLines R.lines 0).and
    (sidesOk R ν R.sides 1000000000000))))

end

end TriangleGame.GroupModel.Chk
