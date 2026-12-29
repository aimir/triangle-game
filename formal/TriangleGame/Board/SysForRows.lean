module

public import TriangleGame.Board.SysForReq

/-!
# The two kinds of rows

For a class the balances come from Lemma 14 of the text and Proposition `p:pair`, for the vertex `x₀` from the flags
at the checkpoint `s0` and from Lemma `l:last`.
-/

@[expose] public section

open Finset

namespace TriangleGame.SysForAux

variable {n : ℕ} {K : Cst} {Z : Str} {P : Course (Pr n)} {T s0 : ℕ} {x₀ : Fin n} {C ε : ℝ}

theorem row_clsSet (B : Kp (cls K Z P s0)) : row (cls K Z P s0) x₀ (some B) = clsSet K Z P s0 B.1 := by
  ext x
  rw [mem_row_some, clsSet, mem_filter, Jc, Subtype.ext_iff]
  simp

/-- The errors of `S` before the averages. -/
def ddO {M : ℕ} {f : Fin n → Fin M} (e : Fin n → ℝ) (d : Fin n → Fin n → ℝ) : Option (Kp f) → Fin n → Fin n → ℝ
  | none => fun _ y => e y
  | some _ => d

open Classical in
/-- The errors of the densities in the hits: claims after `s0`. -/
noncomputable def ΔO {M : ℕ} {f : Fin n → Fin M} (K : Cst) (P : Course (Pr n)) (s0 T : ℕ) :
    Option (Kp f) → Fin n → Fin n → ℝ
  | none => fun k y => if k ∈ Ot P s0 y \ Ot P T y then K.C₀ else 0
  | some _ => fun _ _ => 0

noncomputable def E₀O {M : ℕ} {f : Fin n → Fin M} (K : Cst) (Z : Str) (C ε : ℝ) : Option (Kp f) → ℝ
  | none => (Z.N K * Z.ξ + C * Z.ν ^ (1 / 4 : ℝ) + ε) * n
  | some _ => Z.N K * ε * n ^ 2

noncomputable def E₁O {M : ℕ} {f : Fin n → Fin M} (Z : Str) (ε : ℝ) : Option (Kp f) → ℝ
  | none => (Z.ξ + ε) * n
  | some _ => ε * n ^ 2

noncomputable def E₄O {M : ℕ} {f : Fin n → Fin M} (x₀ : Fin n) (Z : Str) (P : Course (Pr n)) (s0 T : ℕ) (C ε : ℝ) :
    Option (Kp f) → Kp f → ℝ
  | none => fun B => (Z.ξ + ε) * n + C * ∑ y ∈ row f x₀ (some B), om P s0 T y
  | some _ => fun _ => ε * n ^ 2

theorem HC_sub_HP {s : ℕ} (x : Fin n) (Y : Finset (Fin n)) (i : ℕ) :
    (∑ t ∈ range s, if cl K Z.R P t x = i then ((hitBy P t x ∩ Y).card : ℝ) else 0) - K.βn n / n *
      (∑ t ∈ range s, if cl K Z.R P t x = i then
        ∑ k, (if s(x, k) ∈ (P t).free then gs K P t * ∑ y ∈ Ot P t x ∩ Y, Dt K P t k y else 0) else 0) =
      n * DelA K Z.R P s Y x i := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast x.pos.ne'
  unfold DelA
  rw [mul_div_cancel₀ _ hn, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  split_ifs <;> ring

/-- The row of a class. -/
theorem rowIn_some {M : ℕ} {f : Fin n → Fin M} (hB : Basic K P T) (hb : BulkOk K Z.R ε P T) (hε : 0 ≤ ε)
    {e : Fin n → ℝ} {d : Fin n → Fin n → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    (hS : ∀ x y, ∀ t ≤ T, s(x, y) ∈ op P t →
      |St K P t x y - Sci K Z.R P T x y (cl K Z.R P t x) (cl K Z.R P t y)| ≤ C / Z.R + d x y) (A : Kp f) :
    RowIn f x₀ K Z P T C (ddO e d) (ΔO K P s0 T) (E₀O K Z C ε) (E₁O Z ε) (some A) where
  dd_nonneg := hd
  Δ_nonneg _ _ := le_rfl
  E₀_nonneg := by simp only [E₀O]; positivity
  E₁_nonneg := by simp only [E₁O]; positivity
  free := by
    refine ⟨fun x t y => 1 - St K P t x y, fun x _ t ht y hf => ?_, fun B i _ => ?_⟩
    · have ho := closed_mem_op hB ht (free_closed hB ht hf)
      have h1 := (abs_le.1 (hS x y t ht.le ho)).2
      have h2 := hB.hyp t ht x y ho
      refine ⟨?_, ((le_max_left _ _).trans (le_max_left _ _)).trans h2, (le_max_right _ _).trans h2⟩
      simp only [ddO]
      linarith
    · simp only [← sum_DelF (Z := Z) hB le_rfl, E₀O]
      rw [← mul_sum, sum_comm]
      have h1 : ∀ j ∈ Icc 1 (Z.N K), -(ε * n) ≤ ∑ x ∈ row f x₀ (some A), DelF K Z.R P T (row f x₀ (some B)) x i j :=
        fun j _ => (abs_le.1 (hb _ _ T le_rfl i j).1).1
      have h2 := mul_le_mul_of_nonneg_left (sum_le_sum h1) (Nat.cast_nonneg (α := ℝ) n)
      refine le_trans (le_of_eq ?_) h2
      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  hits := by
    refine ⟨fun t k y => Dt K P t k y, fun t _ k y => ?_, fun B i _ => ?_⟩
    · simp only [ΔO, sub_zero]; exact Dle_le_Dt le_rfl y
    · unfold HC HP
      simp only [HC_sub_HP, E₁O]
      rw [← mul_sum]
      have h1 := (abs_le.1 (hb (row f x₀ (some A)) (row f x₀ (some B)) T le_rfl i 1).2).1
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
      refine le_trans (le_of_eq ?_) h2
      ring

/-- The row of the vertex `x₀`. -/
theorem rowIn_none (hB : Basic K P T) (hs : s0 ≤ T) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hc : Clean K Z P s0 x₀)
    (hl : LastOk K Z C ε P T s0 x₀)
    {e : Fin n → ℝ} {d : Fin n → Fin n → ℝ} (he : ∀ y, 0 ≤ e y)
    (hS : ∀ y, ∀ t ≤ T, s(x₀, y) ∈ op P t →
      St K P t x₀ y ≤ Sci K Z.R P T x₀ y (cl K Z.R P t x₀) (cl K Z.R P t y) + C / Z.R + e y ∧
      (s0 ≤ t → Sfr K P s0 t x₀ y ≤ Sci K Z.R P T x₀ y (cl K Z.R P t x₀) (cl K Z.R P t y) + C / Z.R + e y)) :
    RowIn (cls K Z P s0) x₀ K Z P T C (ddO e d) (ΔO K P s0 T) (E₀O K Z C ε) (E₁O Z ε) none where
  dd_nonneg _ y := he y
  Δ_nonneg _ _ := by simp only [ΔO]; split_ifs <;> [exact (C₀_pos K).le; exact le_rfl]
  E₀_nonneg := by
    have := Z.ξ_pos; have := Z.ν_pos
    simp only [E₀O]; positivity
  E₁_nonneg := by
    have := Z.ξ_pos
    simp only [E₁O]; positivity
  free := by
    refine ⟨fun x t y => if t < s0 then 1 - St K P t x y else
      max (max (1 - Sfr K P s0 t x y) (K.hb (lam K P t x))) K.η, fun x hx t ht y hf => ?_, fun B i hi => ?_⟩
    · obtain rfl := (mem_row_none _ _).1 hx
      have ho := closed_mem_op hB ht (free_closed hB ht hf)
      have h1 := hS y t ht.le ho
      simp only [ddO]
      split_ifs with hts
      · have h2 := hB.hyp t ht x y ho
        refine ⟨?_, ((le_max_left _ _).trans (le_max_left _ _)).trans h2, (le_max_right _ _).trans h2⟩
        linarith [h1.1]
      · refine ⟨?_, (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
        refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _))
        linarith [h1.2 (not_lt.1 hts)]
    · have hn : (0 : ℝ) < n := by exact_mod_cast x₀.pos
      simp only [row_clsSet, E₀O]
      rw [show row (cls K Z P s0) x₀ none = {x₀} from rfl, sum_singleton, ← sum_range_add_sum_Ico _ hs]
      have h1 := sum_DelF (Z := Z) hB hs x₀ (clsSet K Z P s0 B.1) i
      have h2 : -(Z.N K * Z.ξ) ≤ ∑ j ∈ Icc 1 (Z.N K), DelF K Z.R P s0 (clsSet K Z P s0 B.1) x₀ i j := by
        refine le_trans (le_of_eq ?_) (sum_le_sum fun j hj => (hc.f2 B.1 i hi j hj).1)
        rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
      have h3 := mul_le_mul_of_nonneg_left h2 hn.le
      have h4 := hl.b B.1 i hi
      rw [le_div_iff₀ hn] at h4
      rw [h1] at h3
      refine le_trans (le_of_eq ?_) (add_le_add (h3.trans (le_of_eq ?_)) (h4.trans (le_of_eq ?_)))
      · ring
      · refine sum_congr rfl fun t ht => ?_
        simp only [ite_eq_left (mem_range.1 ht)]
      · refine sum_congr rfl fun t ht => ?_
        simp only [ite_eq_right (not_lt.2 (mem_Ico.1 ht).1)]
  hits := by
    classical
    refine ⟨fun t k y => if t < s0 then Dt K P t k y else Dt K P s0 k y, fun t ht k y => ?_, fun B i hi => ?_⟩
    · have hΔ : (0 : ℝ) ≤ if k ∈ Ot P s0 y \ Ot P T y then K.C₀ else 0 := by
        split_ifs <;> [exact (C₀_pos K).le; exact le_rfl]
      have h1 : Dle K Z.R P T (cl K Z.R P t k - 1) k y ≤ Dt K P t k y := Dle_le_Dt le_rfl y
      simp only [ΔO]
      by_cases hts : t < s0
      · simp only [ite_eq_left hts]; linarith
      · simp only [ite_eq_right hts]
        have h3 := DS_le_add hB (range s0) (range_subset_range.2 ht.le) k y
        have h4 : (if ∃ s ∈ range t \ range s0, s(k, y) ∈ (P s).free then K.C₀ else 0) ≤
            if k ∈ Ot P s0 y \ Ot P T y then K.C₀ else 0 := by
          by_cases h5 : ∃ s ∈ range t \ range s0, s(k, y) ∈ (P s).free
          · obtain ⟨s, hs', h4⟩ := h5
            simp only [mem_sdiff, mem_range, not_lt] at hs'
            have hsT := hs'.1.trans ht
            have h5 := free_closed hB hsT h4
            rw [Sym2.eq_swap] at h5
            have h6 : k ∈ Ot P s0 y \ Ot P T y :=
              mem_sdiff.2 ⟨mem_Ot.2 (op_anti hs'.2 (closed_mem_op hB hsT h5)), fun h6 =>
                (mem_op.1 (mem_Ot.1 h6)).2 s hsT h5⟩
            rw [ite_eq_left h6]
            split_ifs <;> [exact le_rfl; exact (C₀_pos K).le]
          · rw [ite_eq_right h5]; exact hΔ
        rw [Dt_eq] at h1 ⊢
        linarith
    · have hn : (0 : ℝ) < n := by exact_mod_cast x₀.pos
      simp only [row_clsSet, E₁O]
      rw [show row (cls K Z P s0) x₀ none = {x₀} from rfl, sum_singleton]
      unfold HC HP
      rw [← sum_range_add_sum_Ico _ hs, ← sum_range_add_sum_Ico _ hs]
      have h1 := HC_sub_HP (K := K) (Z := Z) (P := P) (s := s0) x₀ (clsSet K Z P s0 B.1) i
      have h2 := mul_le_mul_of_nonneg_left (hc.f2 B.1 i hi 1 (mem_Icc.2 ⟨le_rfl, one_le_N K Z⟩)).2 hn.le
      have h3 := hl.c B.1 i hi
      rw [sub_le_iff_le_add, div_add' _ _ _ hn.ne', div_le_div_iff_of_pos_right hn] at h3
      have e1 : (∑ t ∈ range s0, if cl K Z.R P t x₀ = i then ∑ k, (if s(x₀, k) ∈ (P t).free then gs K P t *
            ∑ y ∈ Ot P t x₀ ∩ clsSet K Z P s0 B.1, (if t < s0 then Dt K P t k y else Dt K P s0 k y) else 0) else 0) =
          ∑ t ∈ range s0, if cl K Z.R P t x₀ = i then ∑ k, (if s(x₀, k) ∈ (P t).free then gs K P t *
            ∑ y ∈ Ot P t x₀ ∩ clsSet K Z P s0 B.1, Dt K P t k y else 0) else 0 :=
        sum_congr rfl fun t ht => by simp only [ite_eq_left (mem_range.1 ht)]
      have e2 : K.βn n / n * (∑ t ∈ Ico s0 T, if cl K Z.R P t x₀ = i then ∑ k, (if s(x₀, k) ∈ (P t).free then
            gs K P t * ∑ y ∈ Ot P t x₀ ∩ clsSet K Z P s0 B.1, (if t < s0 then Dt K P t k y else Dt K P s0 k y)
              else 0) else 0) =
          ∑ t ∈ Ico s0 T, if cl K Z.R P t x₀ = i then K.βn n / n * ∑ k, (if s(x₀, k) ∈ (P t).free then gs K P t *
            ∑ y ∈ Ot P t x₀ ∩ clsSet K Z P s0 B.1, Dt K P s0 k y else 0) else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun t ht => ?_
        simp only [ite_eq_right (not_lt.2 (mem_Ico.1 ht).1), mul_ite, mul_zero]
      rw [e1, mul_add, e2]
      linarith

/-! ### The upper bounds for the weights -/

theorem E₄O_nonneg {M : ℕ} {f : Fin n → Fin M} (hC : 0 ≤ C) (hε : 0 ≤ ε) (a : Option (Kp f)) (B : Kp f) :
    0 ≤ E₄O x₀ Z P s0 T C ε a B := by
  have := Z.ξ_pos
  cases a with
  | none =>
    simp only [E₄O]
    have h : 0 ≤ ∑ y ∈ row f x₀ (some B), om P s0 T y := sum_nonneg fun y _ => by unfold om; positivity
    positivity
  | some A => simp only [E₄O]; positivity

theorem weight_some {M : ℕ} {f : Fin n → Fin M} (hp : PairOk K ε P T) (A B : Kp f) (i : ℕ) :
    ∑ x ∈ row f x₀ (some A), ∑ y ∈ row f x₀ (some B) ∩ Ot P (tauN K Z.R P T x i) x, Wt K P (tauN K Z.R P T x i) x y ≤
      (row f x₀ (some A)).card * (row f x₀ (some B)).card + E₄O x₀ Z P s0 T C ε (some A) B :=
  hp _ _ (fun x => tauN K Z.R P T x i) fun _ => tauN_le _ _ _ _ _ _

theorem weight_none (hl : LastOk K Z C ε P T s0 x₀) (B : Kp (cls K Z P s0)) (i : ℕ) :
    ∑ x ∈ row (cls K Z P s0) x₀ none, ∑ y ∈ row (cls K Z P s0) x₀ (some B) ∩ Ot P (tauN K Z.R P T x i) x,
        Wt K P (tauN K Z.R P T x i) x y ≤
      (row (cls K Z P s0) x₀ none).card * (row (cls K Z P s0) x₀ (some B)).card + E₄O x₀ Z P s0 T C ε none B := by
  have h := hl.d B.1 (tauN K Z.R P T x₀ i) (tauN_le _ _ _ _ _ _)
  simp only [E₄O, row_clsSet]
  rw [show row (cls K Z P s0) x₀ none = {x₀} from rfl, sum_singleton, card_singleton, Nat.cast_one, one_mul]
  linarith

end TriangleGame.SysForAux
