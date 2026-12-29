module

public import TriangleGame.Board.SysForAvg

/-!
# Errors in total, and the errors of the averages

An error is a function `w a x y` of the row and of the pair. `Tot w c` says that it is small in total: for the row of
a single vertex the average over `y` is at most `c`, for the classes the average over all pairs. The errors that come
from the step to the averages (`dS`, `dL`, `dU`, `dQ`) are small in this sense, by Lemma `l:avg`.
-/

@[expose] public section

open Finset

namespace TriangleGame.SysForAux

variable {n M : ℕ} {f : Fin n → Fin M}

/-! ### Errors in total -/

/-- The error `w` is at most `c` in total. -/
structure Tot (f : Fin n → Fin M) (w : Option (Kp f) → Fin n → Fin n → ℝ) (c : ℝ) : Prop where
  star : ∀ x, ∑ y, w none x y ≤ c * n
  cls : ∑ x, ∑ y, w (some (Jc f x)) x y ≤ c * n ^ 2

theorem Tot.add {w w' : Option (Kp f) → Fin n → Fin n → ℝ} {c c' : ℝ} (h : Tot f w c) (h' : Tot f w' c') :
    Tot f (fun a x y => w a x y + w' a x y) (c + c') where
  star x := by simp only [sum_add_distrib, add_mul]; exact add_le_add (h.star x) (h'.star x)
  cls := by simp only [sum_add_distrib, add_mul]; exact add_le_add h.cls h'.cls

theorem Tot.mul {w : Option (Kp f) → Fin n → Fin n → ℝ} {c : ℝ} (h : Tot f w c) {b : ℝ} (hb : 0 ≤ b) :
    Tot f (fun a x y => b * w a x y) (b * c) where
  star x := by simp only [← mul_sum, mul_assoc]; exact mul_le_mul_of_nonneg_left (h.star x) hb
  cls := by simp only [← mul_sum, mul_assoc]; exact mul_le_mul_of_nonneg_left h.cls hb

theorem Tot.sum {ι : Type*} (I : Finset ι) {w : ι → Option (Kp f) → Fin n → Fin n → ℝ} {c : ℝ}
    (h : ∀ i ∈ I, Tot f (w i) c) : Tot f (fun a x y => ∑ i ∈ I, w i a x y) (I.card * c) := by
  classical
  induction I using Finset.induction_on with
  | empty => constructor <;> simp
  | insert i I hi ih =>
    have h1 := (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))
    simp only [sum_insert hi, card_insert_of_notMem hi]
    convert h1 using 1
    push_cast; ring

theorem Tot.of_row {w : Option (Kp f) → Fin n → Fin n → ℝ} {c : ℝ} (h : ∀ a x, ∑ y, w a x y ≤ c * n) :
    Tot f w c where
  star := h none
  cls := by
    refine (sum_le_sum fun x _ => h _ x).trans (le_of_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem Tot.const (c : ℝ) : Tot f (fun _ _ _ => c) c := Tot.of_row fun _ _ => by
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]; exact le_rfl

theorem Tot.diag : Tot f (fun _ x y => if x = y then 1 else 0) (1 / n) := Tot.of_row fun _ x => by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast x.pos.ne'
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  field_simp; exact le_rfl

theorem Tot.mono {w : Option (Kp f) → Fin n → Fin n → ℝ} {c c' : ℝ} (h : Tot f w c) (hc : c ≤ c') : Tot f w c' where
  star x := (h.star x).trans (by gcongr)
  cls := h.cls.trans (by gcongr)

theorem Tot.le {w w' : Option (Kp f) → Fin n → Fin n → ℝ} {c : ℝ} (h : Tot f w c) (hw : ∀ a x y, w' a x y ≤ w a x y) :
    Tot f w' c where
  star x := (sum_le_sum fun y _ => hw _ x y).trans (h.star x)
  cls := (sum_le_sum fun x _ => sum_le_sum fun y _ => hw _ x y).trans h.cls

/-- The error of an average over a product `row a × B`: `E` is an error for the whole product, `w` one for each pair. -/
noncomputable def errOf (f : Fin n → Fin M) (x₀ : Fin n) (E : Option (Kp f) → Kp f → ℝ)
    (w : Option (Kp f) → Fin n → Fin n → ℝ) (a : Option (Kp f)) (B : Kp f) : ℝ :=
  (E a B + ∑ x ∈ row f x₀ a, ∑ y ∈ row f x₀ (some B), w a x y) / ((row f x₀ a).card * (row f x₀ (some B)).card)

variable {x₀ : Fin n} {E : Option (Kp f) → Kp f → ℝ} {w : Option (Kp f) → Fin n → Fin n → ℝ}

theorem errOf_nonneg (hE : ∀ a B, 0 ≤ E a B) (hw : ∀ a x y, 0 ≤ w a x y) (a : Option (Kp f)) (B : Kp f) :
    0 ≤ errOf f x₀ E w a B :=
  div_nonneg (add_nonneg (hE a B) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hw _ _ _)) (by positivity)

theorem sum_ms_errOf (a : Option (Kp f)) :
    ∑ B, ms f B * errOf f x₀ E w a B = (∑ B, E a B + ∑ x ∈ row f x₀ a, ∑ y, w a x y) / (n * (row f x₀ a).card) := by
  have h1 : ∑ x ∈ row f x₀ a, ∑ y, w a x y = ∑ B : Kp f, ∑ x ∈ row f x₀ a, ∑ y ∈ row f x₀ (some B), w a x y :=
    (sum_congr rfl fun x _ => (sum_row f x₀ fun y => w a x y).symm).trans sum_comm
  rw [h1, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun B _ => ?_
  have h2 := (row_card_pos f x₀ (some B)).ne'
  have h3 := (row_card_pos f x₀ a).ne'
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast x₀.pos.ne'
  rw [ms_eq f x₀, errOf]
  field_simp

theorem errOf_star {c c' : ℝ} (hE : ∑ B, E none B ≤ c * n) (hw : Tot f w c') :
    ∑ B, ms f B * errOf f x₀ E w none B ≤ c + c' := by
  have hn : (0 : ℝ) < n := by exact_mod_cast x₀.pos
  rw [sum_ms_errOf]
  simp only [row, sum_singleton, card_singleton, Nat.cast_one, mul_one]
  rw [div_le_iff₀ hn, add_mul]
  exact add_le_add hE (hw.star x₀)

theorem errOf_row {c' : ℝ} (hE : ∀ a B, E a B = 0) (hw : ∀ a x, ∑ y, w a x y ≤ c' * n) (a : Option (Kp f)) :
    ∑ B, ms f B * errOf f x₀ E w a B ≤ c' := by
  have hn : (0 : ℝ) < n := by exact_mod_cast x₀.pos
  have h3 := row_card_pos f x₀ a
  rw [sum_ms_errOf, div_le_iff₀ (by positivity)]
  simp only [hE, sum_const_zero, zero_add]
  refine (sum_le_sum fun x _ => hw a x).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul]; ring

theorem errOf_cls (x₀ : Fin n) {c c' : ℝ} (hE : ∑ A : Kp f, ∑ B, E (some A) B ≤ c * n ^ 2) (hw : Tot f w c') :
    ∑ A : Kp f, ms f A * ∑ B, ms f B * errOf f x₀ E w (some A) B ≤ c + c' := by
  have hn : (0 : ℝ) < n := by exact_mod_cast x₀.pos
  have h1 : ∀ A : Kp f, ms f A * ∑ B, ms f B * errOf f x₀ E w (some A) B =
      (∑ B, E (some A) B + ∑ x ∈ row f x₀ (some A), ∑ y, w (some (Jc f x)) x y) / n ^ 2 := by
    intro A
    have h3 := (row_card_pos f x₀ (some A)).ne'
    have h4 : ∑ x ∈ row f x₀ (some A), ∑ y, w (some (Jc f x)) x y = ∑ x ∈ row f x₀ (some A), ∑ y, w (some A) x y :=
      sum_congr rfl fun x hx => by rw [(mem_row_some f x₀).1 hx]
    rw [sum_ms_errOf, ms_eq f x₀, h4]
    field_simp
  simp only [h1]
  rw [← sum_div, sum_add_distrib, sum_row f x₀ fun x => ∑ y, w (some (Jc f x)) x y, div_le_iff₀ (by positivity), add_mul]
  exact add_le_add hE hw.cls

/-! ### The errors of the averages -/

section Avg

variable {K : Cst} {Z : Str} {P : Course (Pr n)} {T : ℕ}

/-- `S(a, K_y; i, j)` as a sum over the vertices. -/
noncomputable def Sr (f : Fin n → Fin M) (K : Cst) (Z : Str) (P : Course (Pr n)) (T : ℕ) (a : Option (Kp f))
    (x y : Fin n) (i j : ℕ) : ℝ :=
  (∑ k, (rk f a (Dle K Z.R P T i) x k * avgK f (Hi K Z.R P T j) y k +
    avgK f (Dle K Z.R P T j) y k * rk f a (Hi K Z.R P T i) x k)) / n

/-- `λ^i(a)`. -/
noncomputable def Lr (f : Fin n → Fin M) (K : Cst) (Z : Str) (P : Course (Pr n)) (T : ℕ) (a : Option (Kp f))
    (x : Fin n) (i : ℕ) : ℝ := (∑ k, rk f a (Dle K Z.R P T i) x k) / n

/-- `U^i(a, K_y)`. -/
noncomputable def Ur (f : Fin n → Fin M) (K : Cst) (Z : Str) (P : Course (Pr n)) (T : ℕ) (a : Option (Kp f))
    (x y : Fin n) (i : ℕ) : ℝ :=
  (∑ k, ∑ j ∈ Icc 1 (Z.N K), rk f a (Dij K Z.R P T i j) x k * avgK f (Dle K Z.R P T (j - 1)) k y) / n

/-- The density of the common neighbours. -/
noncomputable def Qr (f : Fin n → Fin M) (K : Cst) (Z : Str) (P : Course (Pr n)) (T : ℕ) (a : Option (Kp f))
    (x y : Fin n) (i j : ℕ) : ℝ :=
  (∑ k, rk f a (Dle K Z.R P T i) x k * avgK f (Dle K Z.R P T j) y k) / n

/-- `U` before the averages. -/
noncomputable def Uci (K : Cst) (Z : Str) (P : Course (Pr n)) (T : ℕ) (x y : Fin n) (i : ℕ) : ℝ :=
  (∑ k, ∑ j ∈ Icc 1 (Z.N K), Dij K Z.R P T i j x k * Dle K Z.R P T (j - 1) k y) / n

/-- `Q°(x,y)`. -/
noncomputable def Qci (K : Cst) (Z : Str) (P : Course (Pr n)) (T : ℕ) (x y : Fin n) (i j : ℕ) : ℝ :=
  (∑ k, Dle K Z.R P T i x k * Dle K Z.R P T j y k) / n

noncomputable def dS (f : Fin n → Fin M) (K : Cst) (Z : Str) (P : Course (Pr n)) (T : ℕ) (i j : ℕ) (a : Option (Kp f))
    (x y : Fin n) : ℝ := |Sci K Z.R P T x y i j - Sr f K Z P T a x y i j|

noncomputable def dL (f : Fin n → Fin M) (K : Cst) (Z : Str) (P : Course (Pr n)) (T : ℕ) (i : ℕ) (a : Option (Kp f))
    (x _y : Fin n) : ℝ := |(∑ k, Dle K Z.R P T i x k) / n - Lr f K Z P T a x i|

noncomputable def dU (f : Fin n → Fin M) (K : Cst) (Z : Str) (P : Course (Pr n)) (T : ℕ) (i : ℕ) (a : Option (Kp f))
    (x y : Fin n) : ℝ := |Uci K Z P T x y i - Ur f K Z P T a x y i|

noncomputable def dQ (f : Fin n → Fin M) (K : Cst) (Z : Str) (P : Course (Pr n)) (T : ℕ) (i j : ℕ) (a : Option (Kp f))
    (x y : Fin n) : ℝ := |Qci K Z P T x y i j - Qr f K Z P T a x y i j|

/-- The kernels are close to their averages in the cut norm. -/
structure Near (f : Fin n → Fin M) (K : Cst) (Z : Str) (P : Course (Pr n)) (T : ℕ) (g : ℝ) : Prop where
  nonneg : 0 ≤ g
  d : ∀ i ∈ Icc 1 (Z.N K), ∀ j ∈ Icc 1 (Z.N K), CutLe g (Dij K Z.R P T i j) (avgK f (Dij K Z.R P T i j))
  dle : ∀ i ≤ Z.N K, CutLe g (Dle K Z.R P T i) (avgK f (Dle K Z.R P T i))
  h : ∀ i ∈ Icc 1 (Z.N K), CutLe g (Hi K Z.R P T i) (avgK f (Hi K Z.R P T i))

theorem near_of_avgOk {g : ℝ} {s0 : ℕ} (hn : 0 < n) (h : AvgOk K Z g P T s0) : Near (cls K Z P s0) K Z P T g := by
  have hg : 0 ≤ g := cutLe_nonneg (h.h 1 (mem_Icc.2 ⟨le_rfl, one_le_N K Z⟩)) hn
  refine ⟨hg, h.d, fun i hi => ?_, h.h⟩
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · have h1 : Dle K Z.R P T 0 = fun _ _ => 0 := by funext x y; exact Dle_zero _ _ _ _ _ _
    intro X Y
    rw [h1]
    simp only [avgK, sum_const_zero, zero_div, sub_zero, abs_zero]
    positivity
  · exact h.dle i (mem_Icc.2 ⟨h0, hi⟩)

variable {g : ℝ}

theorem abs_le_cc {v C : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ C) (hC : C ≤ K.C₀ + 1) : |v| ≤ K.C₀ + 1 := by
  rw [abs_of_nonneg h0]; exact h1.trans hC

theorem dS_tot (hB : Basic K P T) (h : Near f K Z P T g) {i j : ℕ} (hi : i ∈ Icc 1 (Z.N K)) (hj : j ∈ Icc 1 (Z.N K)) :
    Tot f (dS f K Z P T i j) (16 * (K.C₀ + 1) * g) := by
  have hc := C₀_pos K
  have hg := h.nonneg
  have hcc : 0 ≤ K.C₀ + 1 := by linarith
  have c1 : K.C₀ ≤ K.C₀ + 1 := by linarith
  have c2 : 1 ≤ K.C₀ + 1 := by linarith
  have bD : ∀ i x k, |Dle K Z.R P T i x k| ≤ K.C₀ + 1 := fun i x k =>
    abs_le_cc (Dle_nonneg _ _ _ _ _ _ _) (Dle_le hB _ _ _ _) c1
  have bH : ∀ i x k, |Hi K Z.R P T i x k| ≤ K.C₀ + 1 := fun i x k =>
    abs_le_cc (Hi_nonneg _ _ _ _ _ _ _) (Hi_le_one _ _ _ _ _ _ _) c2
  have bD' : ∀ i x k, |avgK f (Dle K Z.R P T i) x k| ≤ K.C₀ + 1 := fun i x k =>
    abs_le_cc (avgK_nonneg f (Dle_nonneg _ _ _ _ _) _ _) (avgK_le f (Dle_le hB _ _) _ _) c1
  have bH' : ∀ i x k, |avgK f (Hi K Z.R P T i) x k| ≤ K.C₀ + 1 := fun i x k =>
    abs_le_cc (avgK_nonneg f (Hi_nonneg _ _ _ _ _) _ _) (avgK_le f (Hi_le_one _ _ _ _ _) _ _) c2
  have hjN := (mem_Icc.1 hj).2
  have hiN := (mem_Icc.1 hi).2
  constructor
  · intro x
    have hn : (0 : ℝ) < n := by exact_mod_cast x.pos
    have h1 : ∀ y, dS f K Z P T i j none x y ≤
        (|∑ k, (Hi K Z.R P T j y k - avgK f (Hi K Z.R P T j) y k) * Dle K Z.R P T i x k| +
          |∑ k, (Dle K Z.R P T j y k - avgK f (Dle K Z.R P T j) y k) * Hi K Z.R P T i x k|) / n := by
      intro y
      unfold dS Sci Sr
      rw [← sub_div, abs_div, abs_of_pos hn]
      gcongr
      refine le_trans (le_of_eq ?_) (abs_add_le _ _)
      rw [← sum_add_distrib, ← sum_sub_distrib]
      congr 1
      exact sum_congr rfl fun k _ => by simp only [rk]; ring
    refine (sum_le_sum fun y _ => h1 y).trans ?_
    rw [← sum_div, sum_add_distrib, div_le_iff₀ hn]
    have h2 := cutLe_left' (h.h j hj) hcc (bD i x)
    have h3 := cutLe_left' (h.dle j hjN) hcc (bH i x)
    have h4 : 0 ≤ (K.C₀ + 1) * g * (n : ℝ) ^ 2 := by positivity
    linarith
  · rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    have hn : (0 : ℝ) < n := by exact_mod_cast hn0
    have h1 : ∀ x y, dS f K Z P T i j (some (Jc f x)) x y ≤
        (|∑ k, (Dle K Z.R P T i x k * Hi K Z.R P T j y k - avgK f (Dle K Z.R P T i) x k * avgK f (Hi K Z.R P T j) y k)| +
          |∑ k, (Hi K Z.R P T i x k * Dle K Z.R P T j y k -
            avgK f (Hi K Z.R P T i) x k * avgK f (Dle K Z.R P T j) y k)|) / n := by
      intro x y
      unfold dS Sci Sr
      rw [← sub_div, abs_div, abs_of_pos hn]
      gcongr
      refine le_trans (le_of_eq ?_) (abs_add_le _ _)
      rw [← sum_add_distrib, ← sum_sub_distrib]
      congr 1
      exact sum_congr rfl fun k _ => by simp only [rk]; ring
    refine (sum_le_sum fun x _ => sum_le_sum fun y _ => h1 x y).trans ?_
    simp only [← sum_div, sum_add_distrib]
    rw [div_le_iff₀ hn]
    have h2 := cutLe_mul (h.dle i hiN) (h.h j hj) hcc (bH j) (bD' i)
    have h3 := cutLe_mul (h.h i hi) (h.dle j hjN) hcc (bD j) (bH' i)
    linarith

theorem dL_tot (h : Near f K Z P T g) {i : ℕ} (hi : i ≤ Z.N K) : Tot f (dL f K Z P T i) (4 * g) := by
  have hg := h.nonneg
  constructor
  · intro x
    simp only [dL, Lr, rk, sub_self, abs_zero, sum_const_zero]
    positivity
  · rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    have hn : (0 : ℝ) < n := by exact_mod_cast hn0
    have h1 : ∀ x y, dL f K Z P T i (some (Jc f x)) x y =
        |∑ k, (Dle K Z.R P T i x k - avgK f (Dle K Z.R P T i) x k) * 1| / n := by
      intro x y
      unfold dL Lr
      rw [← sub_div, abs_div, abs_of_pos hn, ← sum_sub_distrib]
      simp only [rk, mul_one]
    simp only [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 := cutLe_left (h.dle i hi) (v := fun _ => 1) (by simp)
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) h2
    field_simp

theorem dQ_tot (hB : Basic K P T) (h : Near f K Z P T g) {i j : ℕ} (hi : i ≤ Z.N K) (hj : j ≤ Z.N K) :
    Tot f (dQ f K Z P T i j) (8 * (K.C₀ + 1) * g) := by
  have hc := C₀_pos K
  have hg := h.nonneg
  have hcc : 0 ≤ K.C₀ + 1 := by linarith
  have c1 : K.C₀ ≤ K.C₀ + 1 := by linarith
  have bD : ∀ i x k, |Dle K Z.R P T i x k| ≤ K.C₀ + 1 := fun i x k =>
    abs_le_cc (Dle_nonneg _ _ _ _ _ _ _) (Dle_le hB _ _ _ _) c1
  have bD' : ∀ i x k, |avgK f (Dle K Z.R P T i) x k| ≤ K.C₀ + 1 := fun i x k =>
    abs_le_cc (avgK_nonneg f (Dle_nonneg _ _ _ _ _) _ _) (avgK_le f (Dle_le hB _ _) _ _) c1
  constructor
  · intro x
    have hn : (0 : ℝ) < n := by exact_mod_cast x.pos
    have h1 : ∀ y, dQ f K Z P T i j none x y =
        |∑ k, (Dle K Z.R P T j y k - avgK f (Dle K Z.R P T j) y k) * Dle K Z.R P T i x k| / n := by
      intro y
      unfold dQ Qci Qr
      rw [← sub_div, abs_div, abs_of_pos hn, ← sum_sub_distrib]
      congr 2
      exact sum_congr rfl fun k _ => by simp only [rk]; ring
    simp only [h1]
    rw [← sum_div, div_le_iff₀ hn]
    have h2 := cutLe_left' (h.dle j hj) hcc (bD i x)
    have h4 : 0 ≤ (K.C₀ + 1) * g * (n : ℝ) ^ 2 := by positivity
    linarith
  · rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    have hn : (0 : ℝ) < n := by exact_mod_cast hn0
    have h1 : ∀ x y, dQ f K Z P T i j (some (Jc f x)) x y =
        |∑ k, (Dle K Z.R P T i x k * Dle K Z.R P T j y k -
          avgK f (Dle K Z.R P T i) x k * avgK f (Dle K Z.R P T j) y k)| / n := by
      intro x y
      unfold dQ Qci Qr
      rw [← sub_div, abs_div, abs_of_pos hn, ← sum_sub_distrib]
      simp only [rk]
    simp only [h1, ← sum_div]
    rw [div_le_iff₀ hn]
    have h2 := cutLe_mul (h.dle i hi) (h.dle j hj) hcc (bD j) (bD' i)
    linarith

theorem dU_tot (hB : Basic K P T) (h : Near f K Z P T g) {i : ℕ} (hi : i ∈ Icc 1 (Z.N K)) :
    Tot f (dU f K Z P T i) (Z.N K * (8 * (K.C₀ + 1) * g)) := by
  have hc := C₀_pos K
  have hg := h.nonneg
  have hcc : 0 ≤ K.C₀ + 1 := by linarith
  have c1 : K.C₀ ≤ K.C₀ + 1 := by linarith
  have bD : ∀ i x k, |Dle K Z.R P T i x k| ≤ K.C₀ + 1 := fun i x k =>
    abs_le_cc (Dle_nonneg _ _ _ _ _ _ _) (Dle_le hB _ _ _ _) c1
  have bE : ∀ j x k, |Dij K Z.R P T i j x k| ≤ K.C₀ + 1 := fun j x k =>
    abs_le_cc (Dij_nonneg _ _ _ _ _ _ _ _) (Dij_le hB _ _ _ _ _) c1
  have bE' : ∀ j x k, |avgK f (Dij K Z.R P T i j) x k| ≤ K.C₀ + 1 := fun j x k =>
    abs_le_cc (avgK_nonneg f (Dij_nonneg _ _ _ _ _ _) _ _) (avgK_le f (Dij_le hB _ _ _) _ _) c1
  -- the error of a single cell `j`
  let u : ℕ → Option (Kp f) → Fin n → Fin n → ℝ := fun j a x y =>
    |∑ k, (Dij K Z.R P T i j x k * Dle K Z.R P T (j - 1) k y -
      rk f a (Dij K Z.R P T i j) x k * avgK f (Dle K Z.R P T (j - 1)) k y)| / n
  have h1 : ∀ a x y, dU f K Z P T i a x y ≤ ∑ j ∈ Icc 1 (Z.N K), u j a x y := by
    intro a x y
    unfold dU Uci Ur
    simp only [u]
    rw [← sub_div, abs_div, Nat.abs_cast, ← sum_sub_distrib, ← sum_div]
    gcongr
    refine le_trans (le_of_eq ?_) (abs_sum_le_sum_abs _ _)
    rw [sum_comm]
    congr 1
    exact sum_congr rfl fun k _ => by rw [sum_sub_distrib]
  have h2 : ∀ j ∈ Icc 1 (Z.N K), Tot f (u j) (8 * (K.C₀ + 1) * g) := by
    intro j hj
    have hj' : j - 1 ≤ Z.N K := (Nat.sub_le _ _).trans (mem_Icc.1 hj).2
    constructor
    · intro x
      have hn : (0 : ℝ) < n := by exact_mod_cast x.pos
      simp only [u, rk]
      rw [← sum_div, div_le_iff₀ hn]
      have h3 := cutLe_right' (h.dle _ hj') hcc (bE j x)
      have h4 : 0 ≤ (K.C₀ + 1) * g * (n : ℝ) ^ 2 := by positivity
      refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_)) (h3.trans (by linarith))
      congr 1
      exact sum_congr rfl fun k _ => by ring
    · rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp
      have hn : (0 : ℝ) < n := by exact_mod_cast hn0
      simp only [u, rk, ← sum_div]
      rw [div_le_iff₀ hn]
      have h3 := cutLe_mul_right (h.d i hi j hj) (h.dle _ hj') hcc (bD (j - 1)) (bE' j)
      linarith
  have h3 := (Tot.sum _ h2).le h1
  rwa [Nat.card_Icc, Nat.add_sub_cancel] at h3

end Avg

end TriangleGame.SysForAux
