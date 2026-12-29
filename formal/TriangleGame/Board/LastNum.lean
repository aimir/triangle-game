module

public import TriangleGame.Board.LastBase
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Common part of the proof of Lemma 6 (`l:last`): numbers, and counting of claims at one vertex
-/

@[expose] public section

open Finset Filter

namespace TriangleGame

variable {n : ℕ} {K : Cst} {P : Course (Pr n)} {T t : ℕ}

/-! ### Numbers -/

theorem last_β_pos (K : Cst) : 0 < K.β := by linarith [K.β_gt]

theorem last_C₀_pos (K : Cst) : 0 < K.C₀ := by
  have := K.η_pos
  have := last_β_pos K
  unfold Cst.C₀; positivity

theorem last_Λ_pos (K : Cst) : 0 < K.Λ := mul_pos two_pos (last_C₀_pos K)

theorem last_B_pos (K : Cst) : 0 < K.B := by
  have := last_C₀_pos K
  have := last_β_pos K
  unfold Cst.B; positivity

theorem last_q_ge (K : Cst) (n : ℕ) : √(n : ℝ) ≤ K.q n := by
  refine le_trans (Real.sqrt_le_sqrt ?_) (Nat.le_ceil _)
  have := K.β_gt
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem last_q_pos (K : Cst) (hn : 0 < n) : (0 : ℝ) < K.q n :=
  lt_of_lt_of_le (Real.sqrt_pos.2 (by exact_mod_cast hn)) (last_q_ge K n)

theorem last_q_sq (K : Cst) (hn : 0 < n) : (K.q n : ℝ) * K.q n = K.βn n * n := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold Cst.βn; field_simp

theorem last_βn_nonneg (K : Cst) (n : ℕ) : 0 ≤ K.βn n := by unfold Cst.βn; positivity

theorem last_βn_ge (K : Cst) (hn : 0 < n) : K.β ≤ K.βn n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hβ := last_β_pos K
  unfold Cst.βn
  rw [le_div_iff₀ hn']
  calc K.β * n = √(K.β * n) ^ 2 := (Real.sq_sqrt (by positivity)).symm
    _ ≤ _ := by gcongr; exact Nat.le_ceil _

theorem last_βn_le (K : Cst) (hn : 9 ≤ n) : K.βn n ≤ 2 * K.β := by
  have hn' : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have hβ := K.β_gt
  unfold Cst.βn
  rw [div_le_iff₀ (by linarith)]
  have h1 : (K.q n : ℝ) < √(K.β * n) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have h2 : √(K.β * n) ^ 2 = K.β * n := Real.sq_sqrt (by nlinarith)
  have h3 : 3 ≤ √(K.β * n) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h4 : (0 : ℝ) ≤ K.q n := Nat.cast_nonneg _
  nlinarith

/-- `ln n` gets large. -/
theorem last_log_ge (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c

/-- The movement that comes from the services is small. -/
theorem last_move (K : Cst) {A c : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c) : ∀ᶠ n : ℕ in atTop,
    A + c * (Θn n / K.q n) * (n / elln n) ≤ (A + c) * (n : ℝ) ^ (0.43 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (5 : ℝ) (by norm_num : (0 : ℝ) < 0.03)).bound one_pos
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 1] with n h hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (0.43 : ℝ) := Real.one_le_rpow hn' (by norm_num)
  have h2 : Θn n ≤ (n : ℝ) ^ (0.03 : ℝ) := by
    have h3 : Real.log n ^ (5 : ℝ) = Θn n := by rw [Θn]; exact_mod_cast Real.rpow_natCast _ 5
    rw [h3, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn0 _)] at h
    exact (le_abs_self _).trans h
  have h4 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ K.q n := by rw [← Real.sqrt_eq_rpow]; exact last_q_ge K n
  have h5 : (n : ℝ) ^ (1 / 10 : ℝ) ≤ elln n := Nat.le_ceil _
  have h6 : (Θn n / K.q n) * (n / elln n) ≤ (n : ℝ) ^ (0.43 : ℝ) := by
    calc (Θn n / K.q n) * (n / elln n)
        ≤ ((n : ℝ) ^ (0.03 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) * (n / (n : ℝ) ^ (1 / 10 : ℝ)) := by gcongr
      _ = (n : ℝ) ^ (0.43 : ℝ) := by
        rw [← Real.rpow_sub hn0]
        nth_rw 2 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_sub hn0, ← Real.rpow_add hn0]
        norm_num
  calc A + c * (Θn n / K.q n) * (n / elln n) = A * 1 + c * ((Θn n / K.q n) * (n / elln n)) := by ring
    _ ≤ A * (n : ℝ) ^ (0.43 : ℝ) + c * (n : ℝ) ^ (0.43 : ℝ) := by gcongr
    _ = _ := by ring

/-! ### Every pair is closed only once -/

theorem last_sum_excl (A : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (g : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ s ∈ A, p s → g s ≤ C) (hp : ∀ s ∈ A, ∀ u ∈ A, p s → p u → s = u) :
    ∑ s ∈ A, (if p s then g s else 0) ≤ C := by
  by_cases h : ∃ s ∈ A, p s
  · obtain ⟨s, hs, hps⟩ := h
    rw [sum_eq_single s (fun u hu hus => ite_eq_right fun h' => hus (hp u hu s hs h' hps)) fun h' => absurd hs h',
      ite_eq_left hps]
    exact hg s hs hps
  · push Not at h
    rw [sum_eq_zero fun s hs => ite_eq_right (h s hs)]
    exact hC

theorem last_closed (hB : Basic K P T) {s u : ℕ} (hsu : s < u) (hu : u < T) {e : Pr n}
    (he : e ∈ insert (P s).m (P s).cl) : e ∉ insert (P u).m (P u).cl := by
  intro h
  have h1 : e ∈ op P u := by
    rcases mem_insert.1 h with h | h
    · rw [h]; exact hB.legal.maker_mem u hu
    · exact mem_of_mem_erase (hB.legal.cl_sub u hu h)
  exact (mem_sdiff.1 h1).2 (mem_biUnion.2 ⟨s, mem_range.2 hsu, he⟩)

theorem last_closed_unique (hB : Basic K P T) {s u : ℕ} (hs : s < T) (hu : u < T) {e : Pr n}
    (h1 : e ∈ insert (P s).m (P s).cl) (h2 : e ∈ insert (P u).m (P u).cl) : s = u := by
  rcases lt_trichotomy s u with h | h | h
  · exact absurd h2 (last_closed hB h hu h1)
  · exact h
  · exact absurd h1 (last_closed hB h hs h2)

theorem last_free_cl (hB : Basic K P T) {s : ℕ} (hs : s < T) {e : Pr n} (h : e ∈ (P s).free) :
    e ∈ insert (P s).m (P s).cl := mem_insert_of_mem (hB.legal.free_sub s hs h)

theorem last_Dt_le (hB : Basic K P T) (ht : t ≤ T) (x y : Fin n) : Dt K P t x y ≤ K.C₀ :=
  last_sum_excl (range t) (fun s => s(x, y) ∈ (P s).free) (fun s => gs K P s) (last_C₀_pos K).le
    (fun s hs _ => hB.gs_le s ((mem_range.1 hs).trans_le ht)) fun _ hs _ hu h1 h2 =>
    last_closed_unique hB ((mem_range.1 hs).trans_le ht) ((mem_range.1 hu).trans_le ht)
      (last_free_cl hB ((mem_range.1 hs).trans_le ht) h1) (last_free_cl hB ((mem_range.1 hu).trans_le ht) h2)

/-- There are at most `n` free claims at `x`. -/
theorem last_free_count (hB : Basic K P T) (ht : t ≤ T) (A : Finset ℕ) (hA : ∀ s ∈ A, s < t) (x : Fin n) :
    ∑ s ∈ A, ∑ k, (if s(x, k) ∈ (P s).free then (1 : ℝ) else 0) ≤ n := by
  rw [sum_comm]
  calc _ ≤ ∑ _k : Fin n, (1 : ℝ) := sum_le_sum fun k _ => last_sum_excl A
        (fun s => s(x, k) ∈ (P s).free) (fun _ => 1) zero_le_one (fun _ _ _ => le_rfl) fun s hs u hu h1 h2 => last_closed_unique hB ((hA s hs).trans_le ht) ((hA u hu).trans_le ht)
          (last_free_cl hB ((hA s hs).trans_le ht) h1) (last_free_cl hB ((hA u hu).trans_le ht) h2)
    _ = n := by simp

/-- The plays at `x` are counted by the Maker neighbours. -/
theorem last_play_count (hB : Basic K P T) (ht : t ≤ T) (A : Finset ℕ) (hA : ∀ s ∈ A, s < t) (x : Fin n) :
    ∑ s ∈ A, ∑ k, (if (P s).m = s(x, k) then (1 : ℝ) else 0) ≤ K.Λ * K.q n := by
  refine le_trans ?_ (hB.deg t ht x)
  rw [sum_comm]
  calc _ ≤ ∑ k : Fin n, (if k ∈ Nt P t x then (1 : ℝ) else 0) := sum_le_sum fun k _ => ?_
    _ = _ := by simp
  split_ifs with h
  · exact last_sum_excl A (fun s => (P s).m = s(x, k)) (fun _ => 1) zero_le_one (fun _ _ _ => le_rfl)
      fun s hs u hu h1 h2 => last_closed_unique hB ((hA s hs).trans_le ht) ((hA u hu).trans_le ht) (e := s(x, k))
        (by rw [h1]; exact mem_insert_self _ _) (by rw [h2]; exact mem_insert_self _ _)
  · refine (sum_eq_zero fun s hs => ite_eq_right fun h' => h (last_mem_Nt.2 ⟨s, hA s hs, h'⟩)).le

/-- The claims at `x` in the turn `s`: there are at most `q` free ones. -/
theorem last_free_turn (hB : Basic K P T) {s : ℕ} (hs : s < T) (x : Fin n) :
    ∑ k, (if s(x, k) ∈ (P s).free then (1 : ℝ) else 0) ≤ K.q n := by
  have h1 : ((P s).free.card : ℝ) ≤ K.q n := by
    exact_mod_cast (Nat.le_add_right _ _).trans (hB.turn s hs).free_card_le
  refine le_trans ?_ h1
  rw [sum_boole]
  exact_mod_cast card_le_card_of_injOn (fun k => s(x, k)) (fun k hk => (mem_filter.1 hk).2)
    fun k _ k' _ h => Sym2.congr_right.1 h

/-! ### The indicator of a cell -/

theorem last_cell_step (i : ℕ) {a b : ℕ} (h : a ≤ b) :
    |(if b = i then (1 : ℝ) else 0) - if a = i then 1 else 0| ≤
      ((if i ≤ b then 1 else 0) + if i + 1 ≤ b then 1 else 0) -
        ((if i ≤ a then 1 else 0) + if i + 1 ≤ a then 1 else 0) := by
  split_ifs <;> first | omega | norm_num

/-- `1[c_x(t) ≥ b_{i-1}] + 1[c_x(t) ≥ b_i]`: this monotone function bounds the movement of the indicator of a cell. -/
noncomputable def lastCell (K : Cst) (R : ℕ) (P : Course (Pr n)) (x : Fin n) (i t : ℕ) : ℝ :=
  (if i ≤ cl K R P t x then 1 else 0) + if i + 1 ≤ cl K R P t x then 1 else 0

theorem lastCell_mono (K : Cst) (R : ℕ) (P : Course (Pr n)) (x : Fin n) (i t : ℕ) :
    lastCell K R P x i t ≤ lastCell K R P x i (t + 1) :=
  sub_nonneg.1 ((abs_nonneg _).trans (last_cell_step i (last_cl_mono K R P t.le_succ x)))

theorem lastCell_nonneg (K : Cst) (R : ℕ) (P : Course (Pr n)) (x : Fin n) (i t : ℕ) : 0 ≤ lastCell K R P x i t := by
  unfold lastCell; split_ifs <;> norm_num

theorem lastCell_le (K : Cst) (R : ℕ) (P : Course (Pr n)) (x : Fin n) (i t : ℕ) : lastCell K R P x i t ≤ 2 := by
  unfold lastCell; split_ifs <;> norm_num

end TriangleGame
