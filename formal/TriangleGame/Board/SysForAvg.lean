module

public import TriangleGame.Board.ClassesUse
public import TriangleGame.Board.SysForPlay
public import TriangleGame.Board.System

/-!
# The table of the averages over the classes

The classes of a partition `f` are the elements of `Kp f`; the row `none` belongs to the single vertex `x₀`.
`tab` is the table (`avg`) of `part2/finite.tex`; its errors `e`, `e'`, `eh` are arguments. The numbers `S`, `λ`, `U`
of the table are written as sums over the vertices.
-/

@[expose] public section

open Finset

namespace TriangleGame.SysForAux

variable {n M : ℕ}

/-! ### Classes and rows -/

/-- The numbers of the nonempty classes. -/
abbrev Kp (f : Fin n → Fin M) := {J : Fin M // ∃ x, f x = J}

/-- The class of `x`. -/
def Jc (f : Fin n → Fin M) (x : Fin n) : Kp f := ⟨f x, x, rfl⟩

/-- The vertices that belong to the row `a`. -/
def row (f : Fin n → Fin M) (x₀ : Fin n) : Option (Kp f) → Finset (Fin n)
  | none => {x₀}
  | some A => univ.filter fun x => Jc f x = A

/-- The mass of a class. -/
noncomputable def ms (f : Fin n → Fin M) (A : Kp f) : ℝ := ((univ.filter fun y => Jc f y = A).card : ℝ) / n

/-- The average over `A × B`. -/
noncomputable def av (A B : Finset (Fin n)) (W : Fin n → Fin n → ℝ) : ℝ :=
  (∑ x ∈ A, ∑ y ∈ B, W x y) / (A.card * B.card)

variable (f : Fin n → Fin M) (x₀ : Fin n)

theorem mem_row_some {x : Fin n} {A : Kp f} : x ∈ row f x₀ (some A) ↔ Jc f x = A := by simp [row]

theorem mem_row_none {x : Fin n} : x ∈ row f x₀ none ↔ x = x₀ := by simp [row]

theorem mem_row_Jc (x : Fin n) : x ∈ row f x₀ (some (Jc f x)) := (mem_row_some f x₀).2 rfl

theorem row_Jc (x : Fin n) : row f x₀ (some (Jc f x)) = clsOf f x := by
  ext y
  rw [mem_row_some, mem_clsOf, Jc, Jc, Subtype.mk.injEq]

theorem exists_Jc (A : Kp f) : ∃ x, Jc f x = A := by
  obtain ⟨J, x, h⟩ := A
  exact ⟨x, Subtype.ext h⟩

theorem row_nonempty (a : Option (Kp f)) : (row f x₀ a).Nonempty := by
  cases a with
  | none => exact singleton_nonempty _
  | some A => obtain ⟨x, h⟩ := exists_Jc f A; exact ⟨x, (mem_row_some f x₀).2 h⟩

theorem row_card_pos (a : Option (Kp f)) : (0 : ℝ) < (row f x₀ a).card := by
  exact_mod_cast card_pos.2 (row_nonempty f x₀ a)

theorem ms_eq (A : Kp f) : ms f A = ((row f x₀ (some A)).card : ℝ) / n := rfl

include x₀ in
theorem ms_pos (A : Kp f) : 0 < ms f A := by
  have h := row_card_pos f x₀ (some A)
  have hn : (0 : ℝ) < n := by exact_mod_cast x₀.pos
  rw [ms_eq f x₀]; positivity

theorem sum_row (g : Fin n → ℝ) : ∑ B : Kp f, ∑ y ∈ row f x₀ (some B), g y = ∑ y, g y :=
  sum_fiberwise univ (Jc f) g

/-- A sum over the classes with their masses is an average over the vertices. -/
theorem sum_ms (g : Kp f → ℝ) : ∑ B, ms f B * g B = (∑ y, g (Jc f y)) / n := by
  rw [← sum_fiberwise univ (Jc f), sum_div]
  refine sum_congr rfl fun B _ => ?_
  rw [sum_congr rfl fun y hy => by rw [(mem_filter.1 hy).2], sum_const, nsmul_eq_mul, ms]
  ring

theorem sum_ms_one (hn : 0 < n) : ∑ B, ms f B = 1 := by
  have h := sum_ms f fun _ => 1
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, div_self hn'] at h
  exact h

theorem av_nonneg (A B : Finset (Fin n)) {W : Fin n → Fin n → ℝ} (h : ∀ x y, 0 ≤ W x y) : 0 ≤ av A B W :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => h _ _) (by positivity)

theorem av_mul {A B : Finset (Fin n)} (hA : A.Nonempty) (hB : B.Nonempty) (W : Fin n → Fin n → ℝ) :
    (A.card : ℝ) * B.card * av A B W = ∑ x ∈ A, ∑ y ∈ B, W x y := by
  have h1 : (A.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 hA).ne'
  have h2 : (B.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 hB).ne'
  unfold av; field_simp

theorem av_mono {A B : Finset (Fin n)} {W W' : Fin n → Fin n → ℝ} (h : ∀ x ∈ A, ∀ y ∈ B, W x y ≤ W' x y) :
    av A B W ≤ av A B W' := by
  unfold av
  gcongr with x hx y hy
  exact h x hx y hy

theorem av_const {A B : Finset (Fin n)} (hA : A.Nonempty) (hB : B.Nonempty) (c : ℝ) : av A B (fun _ _ => c) = c := by
  have h1 : (A.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 hA).ne'
  have h2 : (B.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 hB).ne'
  simp only [av, sum_const, nsmul_eq_mul]
  field_simp

theorem av_sum {ι : Type*} (I : Finset ι) (A B : Finset (Fin n)) (W : ι → Fin n → Fin n → ℝ) :
    ∑ i ∈ I, av A B (W i) = av A B fun x y => ∑ i ∈ I, W i x y := by
  unfold av
  rw [← sum_div, sum_comm]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]

theorem av_Jc (W : Fin n → Fin n → ℝ) (x y : Fin n) :
    av (row f x₀ (some (Jc f x))) (row f x₀ (some (Jc f y))) W = avgK f W x y := by
  rw [row_Jc, row_Jc]; rfl

/-- The kernel `W`, for a class averaged over the classes. -/
noncomputable def rk (a : Option (Kp f)) (W : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  match a with
  | none => W
  | some _ => avgK f W

theorem sum_ms_row {a : Option (Kp f)} {x : Fin n} (hx : x ∈ row f x₀ a) (W : Fin n → Fin n → ℝ) (g : Kp f → ℝ) :
    ∑ B, ms f B * (av (row f x₀ a) (row f x₀ (some B)) W * g B) = (∑ k, rk f a W x k * g (Jc f k)) / n := by
  cases a with
  | none =>
    obtain rfl := (mem_row_none f x₀).1 hx
    rw [← sum_row f x, sum_div]
    refine sum_congr rfl fun B _ => ?_
    have hc := row_card_pos f x (some B)
    have h1 : ∑ k ∈ row f x (some B), rk f none W x k * g (Jc f k) = (∑ k ∈ row f x (some B), W x k) * g B := by
      rw [sum_mul]
      exact sum_congr rfl fun k hk => by rw [(mem_row_some f x).1 hk, rk]
    rw [h1, ms_eq f x, av]
    simp only [row, sum_singleton, card_singleton, Nat.cast_one, one_mul] at hc ⊢
    field_simp
  | some A =>
    obtain rfl := (mem_row_some f x₀).1 hx
    rw [sum_ms f fun B => av (row f x₀ (some (Jc f x))) (row f x₀ (some B)) W * g B]
    simp only [av_Jc, rk]

theorem rk_nonneg (a : Option (Kp f)) {W : Fin n → Fin n → ℝ} (h : ∀ x y, 0 ≤ W x y) (x y : Fin n) :
    0 ≤ rk f a W x y := by
  cases a with
  | none => exact h x y
  | some A => exact avgK_nonneg f h x y

theorem rk_le (a : Option (Kp f)) {W : Fin n → Fin n → ℝ} {C : ℝ} (h : ∀ x y, W x y ≤ C) (x y : Fin n) :
    rk f a W x y ≤ C := by
  cases a with
  | none => exact h x y
  | some A => exact avgK_le f h x y

/-! ### The table -/

/-- The table of the averages, formula (`avg`), with given errors. -/
noncomputable def tab (K : Cst) (Z : Str) (P : Course (Pr n)) (T : ℕ) (e : Option (Kp f) → Kp f → ℝ)
    (e' : Option (Kp f) → ℕ → Kp f → ℝ) (eh : Option (Kp f) → ℝ) : Sys (Kp f) where
  N := Z.N K
  R := Z.R
  m := ms f
  D a B i j := av (row f x₀ a) (row f x₀ (some B)) (Dij K Z.R P T i j)
  H a B i := av (row f x₀ a) (row f x₀ (some B)) (Hi K Z.R P T i)
  τ a i := (row f x₀ a).inf' (row_nonempty f x₀ a) fun x => tau K Z.R P T x i
  e := e
  e' := e'
  ehat := eh

variable {K : Cst} {Z : Str} {P : Course (Pr n)} {T : ℕ} {e : Option (Kp f) → Kp f → ℝ}
  {e' : Option (Kp f) → ℕ → Kp f → ℝ} {eh : Option (Kp f) → ℝ}

theorem tab_Dle (hB : Basic K P T) (a : Option (Kp f)) (B : Kp f) (i : ℕ) :
    (tab f x₀ K Z P T e e' eh).Dle a B i = av (row f x₀ a) (row f x₀ (some B)) (Dle K Z.R P T i) := by
  unfold Sys.Dle tab
  dsimp only
  simp only [av_sum]
  congr 1
  funext x y
  exact sum_Dij hB Z i x y

variable {f x₀}

theorem tab_S (hB : Basic K P T) {a : Option (Kp f)} {x : Fin n} (hx : x ∈ row f x₀ a) (y : Fin n) (i j : ℕ) :
    (tab f x₀ K Z P T e e' eh).S a (Jc f y) i j =
      (∑ k, (rk f a (Dle K Z.R P T i) x k * avgK f (Hi K Z.R P T j) y k +
        avgK f (Dle K Z.R P T j) y k * rk f a (Hi K Z.R P T i) x k)) / n := by
  unfold Sys.S
  simp only [tab_Dle f x₀ hB, mul_add, sum_add_distrib]
  rw [add_div]
  congr 1
  · refine (sum_ms_row f x₀ hx _ _).trans ?_
    simp only [tab, av_Jc]
  · refine ((sum_congr rfl fun B _ => ?_).trans (sum_ms_row f x₀ hx (Hi K Z.R P T i)
      fun B => av (row f x₀ (some (Jc f y))) (row f x₀ (some B)) (Dle K Z.R P T j))).trans ?_
    · simp only [tab]; ring
    · simp only [av_Jc, mul_comm]

theorem tab_lam (hB : Basic K P T) {a : Option (Kp f)} {x : Fin n} (hx : x ∈ row f x₀ a) (i : ℕ) :
    (tab f x₀ K Z P T e e' eh).lam a i = (∑ k, rk f a (Dle K Z.R P T i) x k) / n := by
  unfold Sys.lam
  simp only [tab_Dle f x₀ hB]
  have h := sum_ms_row f x₀ hx (Dle K Z.R P T i) fun _ => 1
  simp only [mul_one] at h
  exact h

theorem tab_U (hB : Basic K P T) {a : Option (Kp f)} {x : Fin n} (hx : x ∈ row f x₀ a) (y : Fin n) (i : ℕ) :
    (tab f x₀ K Z P T e e' eh).U a (Jc f y) i =
      (∑ k, ∑ j ∈ Icc 1 (Z.N K), rk f a (Dij K Z.R P T i j) x k * avgK f (Dle K Z.R P T (j - 1)) k y) / n := by
  unfold Sys.U
  simp only [tab_Dle f x₀ hB]
  rw [sum_comm]
  rw [sum_comm (s := (univ : Finset (Fin n))), sum_div]
  refine sum_congr rfl fun j _ => ?_
  have h := sum_ms_row f x₀ hx (Dij K Z.R P T i j)
    fun B => av (row f x₀ (some B)) (row f x₀ (some (Jc f y))) (Dle K Z.R P T (j - 1))
  simp only [av_Jc] at h
  rw [← h]
  refine sum_congr rfl fun B _ => ?_
  simp only [tab]; ring

/-- The density of the common neighbours in the table. -/
noncomputable def Qa (s : Sys (Kp f)) (a : Option (Kp f)) (B : Kp f) (i j : ℕ) : ℝ :=
  ∑ L, s.m L * (s.Dle a L i * s.Dle (some B) L j)

theorem tab_Q (hB : Basic K P T) {a : Option (Kp f)} {x : Fin n} (hx : x ∈ row f x₀ a) (y : Fin n) (i j : ℕ) :
    Qa (tab f x₀ K Z P T e e' eh) a (Jc f y) i j =
      (∑ k, rk f a (Dle K Z.R P T i) x k * avgK f (Dle K Z.R P T j) y k) / n := by
  unfold Qa
  simp only [tab_Dle f x₀ hB]
  refine (sum_ms_row f x₀ hx _ _).trans ?_
  simp only [av_Jc]

end TriangleGame.SysForAux
