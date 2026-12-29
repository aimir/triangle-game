module

public import TriangleGame.Board.Flags

/-!
# The use of the cut norm (the parts (a) and (b) of Lemma `l:avg` of `part2/finite.tex`)

General consequences of `CutLe γ W W'`. The kernels are functions on `Fin n × Fin n`; `n` may be `0`.
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ} {γ C : ℝ} {W W' V V' : Fin n → Fin n → ℝ}

theorem cutLe_transpose (h : CutLe γ W W') : CutLe γ (fun x y => W y x) (fun x y => W' y x) := by
  intro X Y
  rw [sum_comm]
  exact h Y X

theorem cutLe_mono {γ' : ℝ} (h : CutLe γ W W') (hγ : γ ≤ γ') : CutLe γ' W W' := fun X Y =>
  (h X Y).trans (mul_le_mul_of_nonneg_right hγ (by positivity))

theorem cutLe_nonneg (h : CutLe γ W W') (hn : 0 < n) : 0 ≤ γ := by
  have h1 := h ∅ ∅
  simp only [sum_empty, abs_zero] at h1
  have : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  exact nonneg_of_mul_nonneg_left h1 this

/-- A bound for all partial sums is a bound for the sum of the absolute values. -/
theorem classes_sum_abs_le {ι : Type*} [Fintype ι] {a : ι → ℝ} {c : ℝ}
    (h : ∀ X : Finset ι, |∑ x ∈ X, a x| ≤ c) : ∑ x, |a x| ≤ 2 * c := by
  classical
  have h1 := le_of_abs_le (h (univ.filter fun x => 0 ≤ a x))
  have h2 := neg_le_of_abs_le (h (univ.filter fun x => ¬ 0 ≤ a x))
  rw [← sum_filter_add_sum_filter_not univ (fun x => 0 ≤ a x) fun x => |a x|]
  have e1 : ∑ x ∈ univ.filter (fun x => 0 ≤ a x), |a x| = ∑ x ∈ univ.filter (fun x => 0 ≤ a x), a x :=
    sum_congr rfl fun x hx => abs_of_nonneg (mem_filter.1 hx).2
  have e2 : ∑ x ∈ univ.filter (fun x => ¬ 0 ≤ a x), |a x| = -∑ x ∈ univ.filter (fun x => ¬ 0 ≤ a x), a x := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun x hx => abs_of_neg (not_le.1 (mem_filter.1 hx).2)
  rw [e1, e2]
  linarith

/-- Lemma `l:avg`(a): `∑_x |∑_k (W - W')(x,k) v(k)| ≤ 4 γ n²` for `|v| ≤ 1`. -/
theorem cutLe_left (h : CutLe γ W W') {v : Fin n → ℝ} (hv : ∀ k, |v k| ≤ 1) :
    ∑ x, |∑ k, (W x k - W' x k) * v k| ≤ 4 * γ * n ^ 2 := by
  have h1 : ∀ X : Finset (Fin n), |∑ x ∈ X, ∑ k, (W x k - W' x k) * v k| ≤ 2 * (γ * n ^ 2) := by
    intro X
    rw [sum_comm]
    calc |∑ k, ∑ x ∈ X, (W x k - W' x k) * v k| ≤ ∑ k, |∑ x ∈ X, (W x k - W' x k) * v k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, |∑ x ∈ X, (W x k - W' x k)| := by
          refine sum_le_sum fun k _ => ?_
          rw [← sum_mul, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hv k)
      _ ≤ 2 * (γ * n ^ 2) := classes_sum_abs_le fun Y => by rw [sum_comm]; exact h X Y
  have h2 := classes_sum_abs_le h1
  linarith

/-- The same with `|v| ≤ C`. -/
theorem cutLe_left' (h : CutLe γ W W') (hC : 0 ≤ C) {v : Fin n → ℝ} (hv : ∀ k, |v k| ≤ C) :
    ∑ x, |∑ k, (W x k - W' x k) * v k| ≤ 4 * C * γ * n ^ 2 := by
  obtain rfl | hC := hC.eq_or_lt
  · have : ∀ k, v k = 0 := fun k => abs_nonpos_iff.1 (hv k)
    simp [this]
  have h1 := cutLe_left h (v := fun k => v k / C) fun k => by
    rw [abs_div, abs_of_pos hC]; exact (div_le_one hC).2 (hv k)
  have h2 : ∀ x, |∑ k, (W x k - W' x k) * v k| = C * |∑ k, (W x k - W' x k) * (v k / C)| := by
    intro x
    rw [← abs_of_pos hC, ← abs_mul, abs_of_pos hC, mul_sum]
    congr 1
    exact sum_congr rfl fun k _ => by field_simp
  simp only [h2, ← mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left h1 hC.le]

/-- Lemma `l:avg`(a), with `(k,x)` in place of `(x,k)`. -/
theorem cutLe_right (h : CutLe γ W W') {v : Fin n → ℝ} (hv : ∀ k, |v k| ≤ 1) :
    ∑ x, |∑ k, (W k x - W' k x) * v k| ≤ 4 * γ * n ^ 2 := cutLe_left (cutLe_transpose h) hv

theorem cutLe_right' (h : CutLe γ W W') (hC : 0 ≤ C) {v : Fin n → ℝ} (hv : ∀ k, |v k| ≤ C) :
    ∑ x, |∑ k, (W k x - W' k x) * v k| ≤ 4 * C * γ * n ^ 2 := cutLe_left' (cutLe_transpose h) hC hv

/-- The bilinear form: `|∑ u(x) (W - W')(x,y) v(y)| ≤ 4 γ n²` for `|u|, |v| ≤ 1`. -/
theorem cutLe_bilin (h : CutLe γ W W') {u v : Fin n → ℝ} (hu : ∀ k, |u k| ≤ 1) (hv : ∀ k, |v k| ≤ 1) :
    |∑ x, ∑ y, u x * (W x y - W' x y) * v y| ≤ 4 * γ * n ^ 2 := by
  refine le_trans ?_ (cutLe_left h hv)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  simp only [mul_assoc, ← mul_sum]
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hu x)

/-- Lemma `l:avg`(b): products of two kernels with values in `[-C,C]`, both summed over the second variable. -/
theorem cutLe_mul {γ' : ℝ} (h : CutLe γ W W') (h' : CutLe γ' V V') (hC : 0 ≤ C) (hV : ∀ x k, |V x k| ≤ C)
    (hW : ∀ x k, |W' x k| ≤ C) :
    ∑ x, ∑ y, |∑ k, (W x k * V y k - W' x k * V' y k)| ≤ 4 * C * (γ + γ') * n ^ 3 := by
  have h1 : ∀ x y, |∑ k, (W x k * V y k - W' x k * V' y k)| ≤
      |∑ k, (W x k - W' x k) * V y k| + |∑ k, (V y k - V' y k) * W' x k| := by
    intro x y
    refine le_trans (le_of_eq ?_) (abs_add_le _ _)
    rw [← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun k _ => by ring
  calc ∑ x, ∑ y, |∑ k, (W x k * V y k - W' x k * V' y k)|
      ≤ ∑ x, ∑ y, (|∑ k, (W x k - W' x k) * V y k| + |∑ k, (V y k - V' y k) * W' x k|) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => h1 x y
    _ = ∑ y, ∑ x, |∑ k, (W x k - W' x k) * V y k| + ∑ x, ∑ y, |∑ k, (V y k - V' y k) * W' x k| := by
        simp only [sum_add_distrib]
        rw [sum_comm]
    _ ≤ ∑ _y : Fin n, 4 * C * γ * n ^ 2 + ∑ _x : Fin n, 4 * C * γ' * n ^ 2 :=
        add_le_add (sum_le_sum fun y _ => cutLe_left' h hC (hV y)) (sum_le_sum fun x _ => cutLe_left' h' hC (hW x))
    _ = 4 * C * (γ + γ') * n ^ 3 := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The same with `V(k,y)` in place of `V(y,k)`. -/
theorem cutLe_mul_right {γ' : ℝ} (h : CutLe γ W W') (h' : CutLe γ' V V') (hC : 0 ≤ C) (hV : ∀ x k, |V x k| ≤ C)
    (hW : ∀ x k, |W' x k| ≤ C) :
    ∑ x, ∑ y, |∑ k, (W x k * V k y - W' x k * V' k y)| ≤ 4 * C * (γ + γ') * n ^ 3 :=
  cutLe_mul h (cutLe_transpose h') hC (fun x k => hV k x) hW

/-- The same with both kernels summed over the first variable. -/
theorem cutLe_mul_left {γ' : ℝ} (h : CutLe γ W W') (h' : CutLe γ' V V') (hC : 0 ≤ C) (hV : ∀ x k, |V x k| ≤ C)
    (hW : ∀ x k, |W' x k| ≤ C) :
    ∑ x, ∑ y, |∑ k, (W k x * V k y - W' k x * V' k y)| ≤ 4 * C * (γ + γ') * n ^ 3 :=
  cutLe_mul (cutLe_transpose h) (cutLe_transpose h') hC (fun x k => hV k x) fun x k => hW k x

/-! ### The averages over the classes -/

variable {M : ℕ} (f : Fin n → Fin M)

theorem mem_clsOf {x x' : Fin n} : x' ∈ clsOf f x ↔ f x' = f x := by simp [clsOf]

theorem clsOf_congr {x x' : Fin n} (h : f x = f x') : clsOf f x = clsOf f x' := by simp only [clsOf, h]

theorem clsOf_card_pos (x : Fin n) : 0 < (clsOf f x).card := card_pos.2 ⟨x, (mem_clsOf f).2 rfl⟩

/-- `W_𝒫` is constant on the products of the classes. -/
theorem avgK_congr (W : Fin n → Fin n → ℝ) {x x' y y' : Fin n} (hx : f x = f x') (hy : f y = f y') :
    avgK f W x y = avgK f W x' y' := by simp only [avgK, clsOf_congr f hx, clsOf_congr f hy]

theorem avgK_le (hW : ∀ x y, W x y ≤ C) (x y : Fin n) : avgK f W x y ≤ C := by
  have h1 : (0 : ℝ) < (clsOf f x).card := by exact_mod_cast clsOf_card_pos f x
  have h2 : (0 : ℝ) < (clsOf f y).card := by exact_mod_cast clsOf_card_pos f y
  rw [avgK, div_le_iff₀ (by positivity)]
  calc ∑ x' ∈ clsOf f x, ∑ y' ∈ clsOf f y, W x' y' ≤ ∑ _x' ∈ clsOf f x, ∑ _y' ∈ clsOf f y, C :=
        sum_le_sum fun _ _ => sum_le_sum fun _ _ => hW _ _
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

theorem avgK_nonneg (hW : ∀ x y, 0 ≤ W x y) (x y : Fin n) : 0 ≤ avgK f W x y :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hW _ _) (by positivity)

theorem avgK_transpose (W : Fin n → Fin n → ℝ) (x y : Fin n) : avgK f (fun x y => W y x) x y = avgK f W y x := by
  rw [avgK, avgK, sum_comm, mul_comm]

/-- The sum of `W` over the product of two classes is the sum of the average. -/
theorem sum_avgK_cls (W : Fin n → Fin n → ℝ) (x y : Fin n) :
    ∑ x' ∈ clsOf f x, ∑ y' ∈ clsOf f y, avgK f W x' y' = ∑ x' ∈ clsOf f x, ∑ y' ∈ clsOf f y, W x' y' := by
  have h1 : ((clsOf f x).card : ℝ) ≠ 0 := by exact_mod_cast (clsOf_card_pos f x).ne'
  have h2 : ((clsOf f y).card : ℝ) ≠ 0 := by exact_mod_cast (clsOf_card_pos f y).ne'
  have : ∀ x' ∈ clsOf f x, ∀ y' ∈ clsOf f y, avgK f W x' y' = avgK f W x y := fun x' hx y' hy =>
    avgK_congr f W ((mem_clsOf f).1 hx) ((mem_clsOf f).1 hy)
  rw [sum_congr rfl fun x' hx => sum_congr rfl (this x' hx)]
  simp only [sum_const, nsmul_eq_mul]
  rw [avgK]
  field_simp

end TriangleGame
