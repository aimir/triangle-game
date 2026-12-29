module

public import TriangleGame.Board.PosBasic
public import TriangleGame.Board.ErrLim

/-!
# Consequences of the rules that need no tests

The inequality (`B:hyp`), the number of the free claims, and the bounds for the number of the turns (Lemma 10(a)).
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ} {K : Cst} {P : Course (Pr n)} {t T : ℕ} {x y : Fin n}

theorem sets_St_le (K : Cst) (P : Course (Pr n)) (t : ℕ) (x y : Fin n) :
    St K P t x y ≤ lam K P t x + lam K P t y := by
  unfold St lam Sc
  rw [← add_div]
  gcongr
  push_cast
  gcongr <;> exact inter_subset_left

/-- (`B:hyp`), with `η`. -/
theorem sets_hyp (h : Small K P t) (ho : s(x, y) ∈ op P t) :
    max (max (K.hb (lam K P t x)) (K.hb (lam K P t y))) K.η ≤ 1 - St K P t x y := by
  have h1 : St K P t x y + max (K.hb (lam K P t x)) (K.hb (lam K P t y)) < 1 - K.δ / 2 := h x y ho
  have h2 : max (K.hb (lam K P t x)) (K.hb (lam K P t y)) ≤ 1 - St K P t x y := by linarith [K.δ_pos]
  refine max_le h2 ?_
  by_cases hx : 1 / 4 ≤ lam K P t x
  · exact ((K.hb_ge _ hx).trans (le_max_left _ _)).trans h2
  by_cases hy : 1 / 4 ≤ lam K P t y
  · exact ((K.hb_ge _ hy).trans (le_max_right _ _)).trans h2
  have := sets_St_le K P t x y
  linarith [K.η_le]

section Core

variable (h : Core K P T) (ht : t < T)
include h ht

theorem sets_free_eq (hm : (P t).m = s(x, y)) : ((P t).free.card : ℝ) = K.q n * (1 - St K P t x y) := by
  have h1 := (h.turn t ht).free_card (sets_core_ne h ht)
  rw [sets_card_thr (sets_core_legal h) ht hm] at h1
  have hq : (K.q n : ℝ) ≠ 0 := by
    exact_mod_cast (sets_q_pos K (zero_lt_one.trans (sets_core_pos h))).ne'
  have h2 : ((P t).free.card : ℝ) + Sc (redAt P t) (op P t) x y = K.q n := by exact_mod_cast h1
  rw [St, mul_sub, mul_div_cancel₀ _ hq]
  linarith

theorem sets_free_ge : K.η * K.q n ≤ (P t).free.card := by
  obtain ⟨a, b, hm⟩ : ∃ a b, (P t).m = s(a, b) :=
    Sym2.ind (f := fun e => ∃ a b, e = s(a, b)) (fun a b => ⟨a, b, rfl⟩) _
  have ho : s(a, b) ∈ op P t := hm ▸ (h.turn t ht).maker_mem
  rw [sets_free_eq h ht hm, mul_comm]
  exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (sets_hyp (h.small t ht) ho)) (Nat.cast_nonneg _)

theorem sets_free_pos : (0 : ℝ) < (P t).free.card := by
  have hq : (0 : ℝ) < K.q n := by exact_mod_cast sets_q_pos K (zero_lt_one.trans (sets_core_pos h))
  exact (mul_pos K.η_pos hq).trans_le (sets_free_ge h ht)

theorem sets_gs_pos : 0 < gs K P t := by
  have hn := zero_lt_one.trans (sets_core_pos h)
  have hq : (0 : ℝ) < K.q n := by exact_mod_cast sets_q_pos K hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact div_pos hn' (mul_pos hq (sets_free_pos h ht))

/-- `g ≤ C₀`. -/
theorem sets_gs_le : gs K P t ≤ K.C₀ := by
  have hn := zero_lt_one.trans (sets_core_pos h)
  have hq : (0 : ℝ) < K.q n := by exact_mod_cast sets_q_pos K hn
  have h1 := sets_free_ge h ht
  have h2 := sets_q_sq_ge K n
  have hβ := sets_β_pos K
  have hη := K.η_pos
  have hf := sets_free_pos h ht
  rw [gs, gw, Cst.C₀, div_le_div_iff₀ (mul_pos hq hf) (mul_pos hη hβ), one_mul]
  calc (n : ℝ) * (K.η * K.β) = K.η * (K.β * n) := by ring
    _ ≤ K.η * (K.q n : ℝ) ^ 2 := by gcongr
    _ = K.q n * (K.η * K.q n) := by ring
    _ ≤ K.q n * (P t).free.card := by gcongr

end Core

/-- Lemma 10(a): the number of the turns. -/
theorem sets_turns (h : Core K P T) : (T : ℝ) ≤ K.C₀ * n * K.q n := by
  have hn := zero_lt_one.trans (sets_core_pos h)
  have hq : (0 : ℝ) < K.q n := by exact_mod_cast sets_q_pos K hn
  have hβ := sets_β_pos K
  have hη := K.η_pos
  have h1 : (T : ℝ) * (K.η * K.q n) ≤ (n : ℝ) ^ 2 / 2 := by
    refine le_trans ?_ (sets_sum_card_free (sets_core_legal h) le_rfl)
    simpa using card_nsmul_le_sum (range T) (fun s => ((P s).free.card : ℝ)) _
      fun s hs => sets_free_ge h (mem_range.1 hs)
  have h2 := sets_q_sq_ge K n
  have h3 : (n : ℝ) ^ 2 / 2 ≤ K.C₀ * n * K.q n * (K.η * K.q n) := by
    have : K.C₀ * n * K.q n * (K.η * K.q n) = n * (K.q n : ℝ) ^ 2 / K.β := by
      unfold Cst.C₀
      field_simp
    rw [this, div_le_div_iff₀ two_pos hβ]
    nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
      mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (sq_nonneg (K.q n : ℝ))]
  exact le_of_mul_le_mul_right (h1.trans h3) (mul_pos hη hq)

theorem sets_turns' (hL : Legal (Erdos778.boardEdges n) P T) : T ≤ n ^ 2 := by
  rw [← sets_card_redAt hL le_rfl]
  refine (card_le_card (sets_redAt_sub hL le_rfl)).trans ?_
  rw [Erdos778.boardEdges, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
    Nat.choose_two_right, sq]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem sets_clk_nonneg (K : Cst) (P : Course (Pr n)) (t : ℕ) (x : Fin n) : 0 ≤ clk K P t x := by
  have : ((Ot P t x).card : ℝ) + 1 ≤ n := by exact_mod_cast sets_card_Ot_le P t x
  have : 0 ≤ ((n : ℝ) - 1 - (Ot P t x).card) / n := div_nonneg (by linarith) (Nat.cast_nonneg _)
  unfold clk
  positivity

end TriangleGame
