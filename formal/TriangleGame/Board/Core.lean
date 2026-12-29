module

public import TriangleGame.Board.Play

/-!
# The rules of the strategy that do not depend on windows and flags, and the first consequences

`Core K P T` describes a play in which Breaker has followed the strategy in the turns before `T`, there is an open
pair at time `T`, and no open pair had a large `Z` before `T`. (So `T` is at most the critical time `t*` of the text.)
All statements of Part II are about such plays. The calibration theorem enters through families of tests:
a statement that needs tests says which ones, `TestFam`, and assumes that the free claims are calibrated for them,
`TestFam.Cal`. At the end all these families are put together.
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ}

/-- Steps (1), (2), (6) of the strategy in turn `t`, and the number of claims in the steps (3)-(5). -/
structure TurnOk (K : Cst) (P : Course (Pr n)) (t : ℕ) : Prop where
  maker_mem : (P t).m ∈ op P t
  pre_sub : (P t).pre ⊆ (op P t).erase (P t).m
  thr_sub : thr P t ⊆ (P t).pre
  free_sub : (P t).free ⊆ (P t).pre \ thr P t
  free_card_le : (P t).free.card + (thr P t).card ≤ K.q n
  free_card : (op P (t + 1)).Nonempty → (P t).free.card + (thr P t).card = K.q n
  pre_card : ((P t).pre.card : ℝ) ≤ (1 + K.ρ / 2) * K.q n
  cl_eq : (P t).cl = (P t).pre ∪ six K P t

/-- No open pair has `Z ≥ 1 - δ/2` at time `t`. -/
def Small (K : Cst) (P : Course (Pr n)) (t : ℕ) : Prop :=
  ∀ x y, s(x, y) ∈ op P t → Zt K P t x y < 1 - K.δ / 2

structure Core (K : Cst) (P : Course (Pr n)) (T : ℕ) : Prop where
  ne : (op P T).Nonempty
  small : ∀ t < T, Small K P t
  turn : ∀ t < T, TurnOk K P t

/-- A finite family of tests with weights. The weight of a test is counted with the factor `1/100`, so that about
fifty families can be put together. -/
structure TestFam (n : ℕ) where
  ι : Type
  [fin : Fintype ι]
  F : ι → Test (Pr n)
  w : ι → ℝ
  w_pos : ∀ i, 0 < w i
  w_sum : ∑ i, w i ≤ 1
  bdd : ∀ i P t e, |F i P t e| ≤ 1
  adapted : ∀ i, Adapted (F i)

attribute [instance] TestFam.fin

/-- The free claims are calibrated for all tests of the family, at all times up to `T`. -/
def TestFam.Cal (K : Cst) (f : TestFam n) (P : Course (Pr n)) (T : ℕ) : Prop :=
  ∀ i, ∀ t ≤ T, Calib (jn n) n (K.q n) K.C₀ (f.w i / 100) (Erdos778.boardEdges n) P (f.F i) t

/-- The facts of Lemma 10 (`B:sets`) of the text, and simple consequences of the rules. -/
structure Basic0 (K : Cst) (P : Course (Pr n)) (T : ℕ) : Prop extends Core K P T where
  legal : Legal (Erdos778.boardEdges n) P T
  /-- Lemma 10(a) -/
  turns : (T : ℝ) ≤ K.C₀ * n * K.q n
  turns' : T ≤ n ^ 2
  deg : ∀ t ≤ T, ∀ x, ((Nt P t x).card : ℝ) ≤ K.Λ * K.q n
  clk_nonneg : ∀ t ≤ T, ∀ x, 0 ≤ clk K P t x
  clk_le : ∀ t ≤ T, ∀ x, clk K P t x ≤ K.T₁
  due : ∀ x, ∑ s ∈ range T, (if x ∈ (P s).m then ((P s).free.card : ℝ) else 0) ≤ 11 / 10 * n
  /-- the inequality (`B:hyp`), with `η` -/
  hyp : ∀ t < T, ∀ x y, s(x, y) ∈ op P t →
    max (max (K.hb (lam K P t x)) (K.hb (lam K P t y))) K.η ≤ 1 - St K P t x y
  free_ge : ∀ t < T, K.η * K.q n ≤ (P t).free.card
  gs_pos : ∀ t < T, 0 < gs K P t
  gs_le : ∀ t < T, gs K P t ≤ K.C₀
  /-- `f_t = q (1 - S_t(e_t))` -/
  free_eq : ∀ t < T, ∀ x y, (P t).m = s(x, y) → ((P t).free.card : ℝ) = K.q n * (1 - St K P t x y)
  /-- Lemma 10(b) -/
  edges : ∀ t ≤ T, ∀ X Y : Finset (Fin n), (((X ×ˢ Y).filter fun p => s(p.1, p.2) ∈ redAt P t).card : ℝ) ≤
    2 / (K.η * K.q n) * X.card * Y.card + (X.card + Y.card) * Real.log n ^ 2

/-- Together with the facts of Lemma 11 (`B:load`) of the text. -/
structure Basic (K : Cst) (P : Course (Pr n)) (T : ℕ) : Prop extends Basic0 K P T where
  /-- the number of pairs closed in one turn -/
  closed_card : ∀ t < T, ((insert (P t).m (P t).cl).card : ℝ) ≤ 3 * K.q n
  /-- Lemma 11(a), also for the turn `T` itself -/
  six_card : ∀ t ≤ T, (P t).m ∈ op P t → (P t).pre ⊆ (op P t).erase (P t).m →
    ((P t).pre.card : ℝ) ≤ (1 + K.ρ / 2) * K.q n → ((six K P t).card : ℝ) ≤ K.ρ * K.q n / 8
  /-- Lemma 11(b), for the elements that are lost; at most one is new -/
  move : ∀ t < T, ∀ x k, s(x, k) ∈ op P (t + 1) →
    (((Nt P t k ∩ Ot P t x) \ (Nt P (t + 1) k ∩ Ot P (t + 1) x)).card : ℝ) ≤ 3 * K.q n / Real.log n ^ 2
  move' : ∀ t < T, ∀ x k,
    ((Nt P (t + 1) k ∩ Ot P (t + 1) x) \ (Nt P t k ∩ Ot P t x)).card ≤ 1
  /-- Lemma 11(c) -/
  ou_card : ∀ t ≤ T, ∀ x, (((Ou K P t x) \ Ot P t x).card : ℝ) ≤ 2 * K.q n / Real.log n ^ 2
  ou_anti : ∀ t < T, ∀ x, Ou K P (t + 1) x ⊆ Ou K P t x
  ou_eq : ∀ t < T, ∀ x, x ∉ served K P t → Ou K P (t + 1) x = Ou K P t x
  ou_served : ∀ t < T, ∀ x k, x ∈ served K P t → s(x, k) ∈ op P (t + 1) →
    ((Nt P (t + 1) k ∩ (Ou K P t x \ Ou K P (t + 1) x)).card : ℝ) < Θn n
  serves : ∀ x, (((range T).filter fun t => x ∈ served K P t).card : ℝ) ≤ n / elln n

/-! ### The statements about large sets -/

/-- Formula (17) (`B:lev`) of the text: the levels are the averages of `D̃`. -/
def LevOk (K : Cst) (ε : ℝ) (P : Course (Pr n)) (T : ℕ) : Prop :=
  ∀ x, ∀ t ≤ T, |lam K P t x - (∑ y, Dt K P t x y) / n| ≤ ε

/-- Lemma 1 (`l:rep`) of `part2/finite.tex`: Maker's neighbourhoods, with weights. The maximum over the times is
expressed by a choice of the times for every `k`. -/
def NbhOk (K : Cst) (ε : ℝ) (P : Course (Pr n)) (T : ℕ) : Prop :=
  ∀ (r : Fin n → ℕ) (φ : Fin n → ℕ → ℝ), (∀ y, Monotone (φ y)) → (∀ y t, 0 ≤ φ y t ∧ φ y t ≤ 1) →
    ∀ t t' : Fin n → ℕ, (∀ k, t k ≤ T) → (∀ k, t' k ≤ T) →
      ∑ k, |(∑ y ∈ (Nt P (t k) k).filter (fun y => t' k < r y), φ y (t' k)) / K.q n -
        (∑ y ∈ univ.filter (fun y => t' k < r y), Dt K P (t k) k y * φ y (t' k)) / n| ≤ ε * n

/-- The set of the `y` for which `xy` is closed in turn `t` by a play at `x`. -/
def hitBy (P : Course (Pr n)) (t : ℕ) (x : Fin n) : Finset (Fin n) :=
  univ.filter fun y => ∃ k, (P t).m = s(x, k) ∧ y ∈ Nt P t k ∩ Ot P t x

/-- The balance `Δ^F_x(1_Y; I_i, I_j)` of the free claims in the turns before `s`. -/
noncomputable def DelF (K : Cst) (R : ℕ) (P : Course (Pr n)) (s : ℕ) (Y : Finset (Fin n)) (x : Fin n) (i j : ℕ) :
    ℝ :=
  (∑ t ∈ range s, ∑ y ∈ Y, if s(x, y) ∈ (P t).free ∧ cl K R P t x = i ∧ cl K R P t y = j then
    1 - K.βn n * gs K P t * (1 - St K P t x y) else 0) / n

/-- The balance `Δ^A_x(1_Y; I_i)` of the pairs closed by plays at `x` in the turns before `s`. -/
noncomputable def DelA (K : Cst) (R : ℕ) (P : Course (Pr n)) (s : ℕ) (Y : Finset (Fin n)) (x : Fin n) (i : ℕ) : ℝ :=
  (∑ t ∈ range s, if cl K R P t x = i then ((hitBy P t x ∩ Y).card : ℝ) -
    K.βn n / n * ∑ k, (if s(x, k) ∈ (P t).free then gs K P t * ∑ y ∈ Ot P t x ∩ Y, Dt K P t k y else 0)
    else 0) / n

/-- Lemma 14 (`B:bulk`) of the text for indicator functions, without the third balance. -/
def BulkOk (K : Cst) (R : ℕ) (ε : ℝ) (P : Course (Pr n)) (T : ℕ) : Prop :=
  ∀ X Y : Finset (Fin n), ∀ s ≤ T, ∀ i j, |∑ x ∈ X, DelF K R P s Y x i j| ≤ ε * n ∧
    |∑ x ∈ X, DelA K R P s Y x i| ≤ ε * n

/-- Proposition 2 (`p:pair`) of `part2/finite.tex`: a pair is closed by its common neighbours. -/
def PairOk (K : Cst) (ε : ℝ) (P : Course (Pr n)) (T : ℕ) : Prop :=
  ∀ (X Y : Finset (Fin n)) (tx : Fin n → ℕ), (∀ x, tx x ≤ T) →
    ∑ x ∈ X, ∑ y ∈ Y ∩ Ot P (tx x) x, Wt K P (tx x) x y ≤ X.card * Y.card + ε * n ^ 2

end TriangleGame
