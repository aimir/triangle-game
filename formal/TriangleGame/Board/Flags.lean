module

public import TriangleGame.Board.Core

/-!
# Classes, flags, and the steps (3)-(5) of the strategy
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ}

/-! ### Classes of vertices -/

/-- `‖W - W'‖_□ ≤ γ`. -/
def CutLe (γ : ℝ) (W W' : Fin n → Fin n → ℝ) : Prop :=
  ∀ X Y : Finset (Fin n), |∑ x ∈ X, ∑ y ∈ Y, (W x y - W' x y)| ≤ γ * n ^ 2

/-- The class of `x` in the partition `f`. -/
def clsOf {M : ℕ} (f : Fin n → Fin M) (x : Fin n) : Finset (Fin n) := univ.filter fun x' => f x' = f x

/-- `W_𝒫`: the average of `W` over the product of the classes of `x` and `y`. -/
noncomputable def avgK {M : ℕ} (f : Fin n → Fin M) (W : Fin n → Fin n → ℝ) (x y : Fin n) : ℝ :=
  (∑ x' ∈ clsOf f x, ∑ y' ∈ clsOf f y, W x' y') / ((clsOf f x).card * (clsOf f y).card)

/-- What the partition of a checkpoint `s` has to satisfy. -/
def ClsOk (K : Cst) (Z : Str) (P : Course (Pr n)) (s : ℕ) (f : Fin n → Fin Z.M) : Prop :=
  (∀ x x', f x = f x' → ∀ i ∈ Icc 1 (Z.N K), ⌊tau K Z.R P s x i / Z.γ⌋ = ⌊tau K Z.R P s x' i / Z.γ⌋) ∧
  ∀ i ∈ Icc 1 (Z.N K), CutLe Z.γ (Hi K Z.R P s i) (avgK f (Hi K Z.R P s i)) ∧
    ∀ j ∈ Icc 1 (Z.N K), CutLe Z.γ (fun x y => Dij K Z.R P s i j x y / K.C₀)
      (avgK f fun x y => Dij K Z.R P s i j x y / K.C₀)

open Classical in
/-- The partition `𝒫_s` of the checkpoint `s`, chosen by a fixed rule. -/
noncomputable def cls (K : Cst) (Z : Str) (P : Course (Pr n)) (s : ℕ) : Fin n → Fin Z.M :=
  if h : ∃ f, ClsOk K Z P s f then h.choose else fun _ => ⟨0, Z.M_pos⟩

/-- The class with the number `J`. -/
noncomputable def clsSet (K : Cst) (Z : Str) (P : Course (Pr n)) (s : ℕ) (J : Fin Z.M) : Finset (Fin n) :=
  univ.filter fun x => cls K Z P s x = J

/-! ### Flags -/

/-- `x` is not flagged at the checkpoint `s`: the numbers (F1), (F2), (F3) of `part2/finite.tex` are at most `ξ`. -/
structure Clean (K : Cst) (Z : Str) (P : Course (Pr n)) (s : ℕ) (x : Fin n) : Prop where
  f1 : ∀ t : Fin n → ℕ, (∀ y, t y ≤ s) →
    ∑ y, |((Nt P (t y) x ∩ Ot P (t y) y).card : ℝ) / K.q n - (∑ k ∈ Ot P (t y) y, Dt K P (t y) x k) / n| ≤ Z.ξ * n
  f2 : ∀ J, ∀ i ∈ Icc 1 (Z.N K), ∀ j ∈ Icc 1 (Z.N K), -Z.ξ ≤ DelF K Z.R P s (clsSet K Z P s J) x i j ∧
    -Z.ξ ≤ DelA K Z.R P s (clsSet K Z P s J) x i
  f3 : ∀ J, ∀ t ≤ s, ∑ y ∈ clsSet K Z P s J ∩ Ot P t x, Wt K P t x y ≤ (clsSet K Z P s J).card + Z.ξ * n

/-! ### Steps (3)-(5) -/

/-- The number of plays at `v` in the turns `a, …, b - 1`. -/
def plays (P : Course (Pr n)) (a b : ℕ) (v : Fin n) : ℕ := ((Ico a b).filter fun s => v ∈ (P s).m).card

/-- The pair `vz` is `w`-fast after Maker's play in turn `t`. -/
def IsFast (K : Cst) (Z : Str) (P : Course (Pr n)) (w t : ℕ) (v z : Fin n) : Prop :=
  Z.σ * K.q n ≤ min (plays P (Z.ck K n w) (t + 1) v) (plays P (Z.ck K n w) (t + 1) z) ∧
    Z.θ * K.q n ≤ max (plays P (Z.ck K n w) (t + 1) v) (plays P (Z.ck K n w) (t + 1) z)

open Classical in
/-- Steps (3), (4), (5) of the strategy in turn `t`: Breaker claims a certain number of pairs of a certain kind,
or all of them. -/
structure StrTurn (K : Cst) (Z : Str) (P : Course (Pr n)) (t : ℕ) : Prop where
  fast : ∀ w, Z.ck K n w ≤ t → t < Z.ck K n (w + 2) → ∀ v ∈ (P t).m,
    (∀ z, s(v, z) ∈ op P (t + 1) → ¬ IsFast K Z P w t v z) ∨
    ∃ C ⊆ Nb (P t).pre v, (∀ z ∈ C, IsFast K Z P w t v z) ∧ K.ρ * K.q n / 20 ≤ C.card
  big : ∃ O, op P (t + 1) ⊆ O ∧ O ⊆ (op P t).erase (P t).m ∧ ∀ v ∈ (P t).m,
    (∀ y, s(v, y) ∈ op P (t + 1) → Zg K (redAt P (t + 1)) O v y < 1 - 3 / 4 * K.δ) ∨
    ∃ C ⊆ Nb (P t).pre v ∩ Nb O v, (∀ y ∈ C, 1 - 3 / 4 * K.δ ≤ Zg K (redAt P (t + 1)) O v y) ∧
      K.ρ * K.q n / 20 ≤ C.card
  kill : ∀ w, Z.ck K n w ≤ t → t < Z.ck K n (w + 1) →
    (∀ x y, ¬ Clean K Z P (Z.ck K n w) x → s(x, y) ∉ op P (t + 1)) ∨
    K.ρ * K.q n / 8 ≤ ((P t).pre.filter fun e => ∃ x ∈ e, ¬ Clean K Z P (Z.ck K n w) x).card

/-- Lemma 12 (`B:fast`) of the text with constants. -/
def FastOk (K : Cst) (Z : Str) (P : Course (Pr n)) (T : ℕ) : Prop :=
  ∀ w x, (((Ico (Z.ck K n w) (min (Z.ck K n (w + 2)) T)).filter fun s =>
    ∃ k, (P s).m = s(x, k) ∧ 2 * Z.θ * K.q n < plays P (Z.ck K n w) s k).card : ℝ) ≤ 3 * Z.σ * K.q n

/-- Lemma 5 (`l:flag`): a vertex that is flagged at a checkpoint has no open pair at the next one. -/
def FlagOk (K : Cst) (Z : Str) (P : Course (Pr n)) (T : ℕ) : Prop :=
  ∀ w, Z.ck K n (w + 1) ≤ T → ∀ x, ¬ Clean K Z P (Z.ck K n w) x → Ot P (Z.ck K n (w + 1)) x = ∅

/-! ### The last two windows -/

/-- `s0` is the checkpoint `s⁰` for the time `T`. -/
def IsS0 (K : Cst) (Z : Str) (n T s0 : ℕ) : Prop :=
  ∃ w, Z.ck K n w < T ∧ T ≤ Z.ck K n (w + 1) ∧ s0 = Z.ck K n (w - 1)

/-- `ω_y`: the share of the pairs at `y` that are closed in the turns `s0, …, T - 1`. -/
noncomputable def om (P : Course (Pr n)) (s0 T : ℕ) (y : Fin n) : ℝ := ((Ot P s0 y \ Ot P T y).card : ℝ) / n

/-- `S^{fr}_t(x,y)`. -/
noncomputable def Sfr (K : Cst) (P : Course (Pr n)) (s0 t : ℕ) (x y : Fin n) : ℝ :=
  (((Nt P t x ∩ Ot P s0 y).card : ℝ) + (Nt P s0 y ∩ Ou K P t x).card) / K.q n

/-- Lemma 6 (`l:last`) for the vertex `x`. `C` is a constant that depends only on `K`. -/
structure LastOk (K : Cst) (Z : Str) (C ε : ℝ) (P : Course (Pr n)) (T s0 : ℕ) (x : Fin n) : Prop where
  a : ∀ y, ∀ t ∈ Icc s0 T, (((Nt P t x \ Nt P s0 x) ∩ Ot P s0 y).card : ℝ) / K.q n ≤
    (∑ k ∈ Ot P s0 y, (Dt K P t x k - Dt K P s0 x k)) / n + ε
  b : ∀ J, ∀ i ∈ Icc 1 (Z.N K), -(C * Z.ν ^ (1 / 4 : ℝ) + ε) ≤
    (∑ t ∈ Ico s0 T, ∑ y ∈ clsSet K Z P s0 J, if s(x, y) ∈ (P t).free ∧ cl K Z.R P t x = i then
      1 - K.βn n * gs K P t * max (max (1 - Sfr K P s0 t x y) (K.hb (lam K P t x))) K.η else 0) / n
  c : ∀ J, ∀ i ∈ Icc 1 (Z.N K),
    (∑ t ∈ Ico s0 T, if cl K Z.R P t x = i then K.βn n / n * ∑ k, (if s(x, k) ∈ (P t).free then
      gs K P t * ∑ y ∈ Ot P t x ∩ clsSet K Z P s0 J, Dt K P s0 k y else 0) else 0) / n - ε ≤
    (∑ t ∈ Ico s0 T, if cl K Z.R P t x = i then ((hitBy P t x ∩ clsSet K Z P s0 J).card : ℝ) else 0) / n
  d : ∀ J, ∀ t ≤ T, ∑ y ∈ clsSet K Z P s0 J ∩ Ot P t x, Wt K P t x y ≤
    (clsSet K Z P s0 J).card + Z.ξ * n + C * ∑ y ∈ clsSet K Z P s0 J, om P s0 T y + ε * n

/-- `S°(x,y;i,j)`. -/
noncomputable def Sci (K : Cst) (R : ℕ) (P : Course (Pr n)) (T : ℕ) (x y : Fin n) (i j : ℕ) : ℝ :=
  (∑ k, (Dle K R P T i x k * Hi K R P T j y k + Dle K R P T j y k * Hi K R P T i x k)) / n

/-- Formula (6) (`Srep`): for most pairs `S` is given by the kernels. -/
def SrepOk (K : Cst) (R : ℕ) (C ε : ℝ) (P : Course (Pr n)) (T : ℕ) : Prop :=
  ∃ d : Fin n → Fin n → ℝ, (∀ x y, 0 ≤ d x y) ∧ ∑ x, ∑ y, d x y ≤ ε * n ^ 2 ∧
    ∀ x y, ∀ t ≤ T, s(x, y) ∈ op P t →
      |St K P t x y - Sci K R P T x y (cl K R P t x) (cl K R P t y)| ≤ C / R + d x y

/-- Lemma 7 (`l:sup`): the upper bound for `S` at a single vertex `x`. -/
def SupOk (K : Cst) (Z : Str) (C ε : ℝ) (P : Course (Pr n)) (T s0 : ℕ) (x : Fin n) : Prop :=
  ∃ e : Fin n → ℝ, (∀ y, 0 ≤ e y) ∧ ∑ y, e y ≤ (Z.ξ + C * Z.ν + ε) * n ∧
    ∀ y, ∀ t ≤ T, s(x, y) ∈ op P t →
      St K P t x y ≤ Sci K Z.R P T x y (cl K Z.R P t x) (cl K Z.R P t y) + C / Z.R + e y ∧
      (s0 ≤ t → Sfr K P s0 t x y ≤ Sci K Z.R P T x y (cl K Z.R P t x) (cl K Z.R P t y) + C / Z.R + e y)

/-- Lemma 4 (`l:avg`): the kernels at time `T` are close to their averages over the classes of `s0`. -/
structure AvgOk (K : Cst) (Z : Str) (γ₁ : ℝ) (P : Course (Pr n)) (T s0 : ℕ) : Prop where
  d : ∀ i ∈ Icc 1 (Z.N K), ∀ j ∈ Icc 1 (Z.N K),
    CutLe γ₁ (Dij K Z.R P T i j) (avgK (cls K Z P s0) (Dij K Z.R P T i j))
  dle : ∀ i ∈ Icc 1 (Z.N K), CutLe γ₁ (Dle K Z.R P T i) (avgK (cls K Z P s0) (Dle K Z.R P T i))
  h : ∀ i ∈ Icc 1 (Z.N K), CutLe γ₁ (Hi K Z.R P T i) (avgK (cls K Z P s0) (Hi K Z.R P T i))
  tau : ∀ x x', cls K Z P s0 x = cls K Z P s0 x' → ∀ i ≤ Z.N K,
    |tau K Z.R P T x i - tau K Z.R P T x' i| ≤ Z.γ + 2 * Z.ν + 3 / n
  om_sum : ∑ y, om P s0 T y ≤ γ₁ * n

end TriangleGame
