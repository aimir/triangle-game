module

public import TriangleGame.Board.LastStep

/-!
# Lemma 6(b) (`l:last`): the free claims at `x`
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ} {K : Cst} {Z : Str} {P : Course (Pr n)} {T t s0 : ℕ} {x : Fin n}

/-- The test `F²`: the indicator of a class and a cell. -/
noncomputable def lastF2 (K : Cst) (Z : Str) (s0 : ℕ) (x : Fin n) (J : Fin Z.M) (i : ℕ) (P : Course (Pr n)) (t : ℕ)
    (k : Fin n) : ℝ :=
  if k ∈ clsSet K Z P s0 J ∧ cl K Z.R P t x = i then 1 else 0

/-- The test `F³`. -/
noncomputable def lastF3 (K : Cst) (Z : Str) (s0 : ℕ) (x : Fin n) (J : Fin Z.M) (i : ℕ) (P : Course (Pr n)) (t : ℕ)
    (k : Fin n) : ℝ :=
  if k ∈ clsSet K Z P s0 J ∧ cl K Z.R P t x = i then lastMu K P s0 t x k else 0

theorem lastF2_abs_le (J : Fin Z.M) (i : ℕ) (P : Course (Pr n)) (t : ℕ) (k : Fin n) :
    |lastF2 K Z s0 x J i P t k| ≤ 1 := by
  unfold lastF2; split_ifs <;> simp

theorem lastF3_abs_le (J : Fin Z.M) (i : ℕ) (P : Course (Pr n)) (t : ℕ) (k : Fin n) :
    |lastF3 K Z s0 x J i P t k| ≤ 1 := by
  unfold lastF3; split_ifs <;> [exact lastMu_abs_le K P s0 t x k; simp]

theorem lastF2_congr {J : Fin Z.M} {i : ℕ} (P P' : Course (Pr n)) (t : ℕ) (hs : s0 ≤ t) (h : ∀ s < t, P s = P' s) :
    lastF2 K Z s0 x J i P t = lastF2 K Z s0 x J i P' t := by
  funext k
  rw [lastF2, lastF2, last_clsSet_congr K Z fun s h' => h s (h'.trans_le hs), last_cl_congr K Z.R h]

theorem lastF3_congr {J : Fin Z.M} {i : ℕ} (P P' : Course (Pr n)) (t : ℕ) (hs : s0 ≤ t) (h : ∀ s < t, P s = P' s) :
    lastF3 K Z s0 x J i P t = lastF3 K Z s0 x J i P' t := by
  funext k
  rw [lastF3, lastF3, last_clsSet_congr K Z fun s h' => h s (h'.trans_le hs), last_cl_congr K Z.R h, lastMu, lastMu,
    last_Sfr_congr K hs h, last_lam_congr K h]

theorem lastF2_Vsum (hB : Basic K P T) (s0 : ℕ) (x : Fin n) (J : Fin Z.M) (i : ℕ) (ht : t ≤ T) :
    Vsum (Erdos778.boardEdges n) P (lastTest s0 x (lastF2 K Z s0 x J i)) t ≤ 3 := by
  have := last_Vsum (s0 := s0) (x := x) hB (lastF2_abs_le (K := K) (s0 := s0) (x := x) J i P)
    (lastCell K Z.R P x i) le_rfl (fun s _ => lastCell_mono K Z.R P x i s)
    (fun s _ _ k _ => by
      have := last_ind_step (k ∈ clsSet K Z P s0 J) i (last_cl_mono K Z.R P s.le_succ x) (u := 1) (v := 1)
        (by simp) (by simp)
      rw [sub_self, abs_zero, add_zero] at this
      rw [ite_self, add_zero]
      exact this) ht
  linarith [lastCell_nonneg K Z.R P x i 0, lastCell_le K Z.R P x i t]

theorem lastF3_Vsum (hB : Basic K P T) (hn : 0 < n) (s0 : ℕ) (x : Fin n) (J : Fin Z.M) (i : ℕ) (ht : t ≤ T) :
    Vsum (Erdos778.boardEdges n) P (lastTest s0 x (lastF3 K Z s0 x J i)) t ≤
      (3 + K.Λ) + Θn n / K.q n * (n / elln n) := by
  have hq := last_q_pos K hn
  have hΘ : 0 ≤ Θn n := pow_nonneg (Real.log_natCast_nonneg n) 5
  have := last_Vsum (s0 := s0) (x := x) hB (lastF3_abs_le (K := K) (s0 := s0) (x := x) J i P)
    (fun t => lastCell K Z.R P x i t + (Nt P t x).card / K.q n) (div_nonneg hΘ hq.le)
    (fun s _ => add_le_add (lastCell_mono K Z.R P x i s) (by
      have := card_le_card (last_Nt_mono P s.le_succ x)
      gcongr))
    (fun s hs h0 k hk => by
      have h1 := last_ind_step (k ∈ clsSet K Z P s0 J) i (last_cl_mono K Z.R P s.le_succ x)
        (lastMu_abs_le K P s0 s x k) (lastMu_abs_le K P s0 (s + 1) x k)
      have h2 := lastMu_step hB hn h0 hs hk
      simp only [lastF3, lastCell] at h1 ⊢
      linarith) ht
  have h1 : ((Nt P t x).card : ℝ) / K.q n ≤ K.Λ := (div_le_iff₀ hq).2 (hB.deg t ht x)
  have h2 : (0 : ℝ) ≤ (Nt P 0 x).card / K.q n := by positivity
  linarith [lastCell_nonneg K Z.R P x i 0, lastCell_le K Z.R P x i t]

/-! ### The loss for plays with a fast partner -/

theorem last_ck_mono (K : Cst) (Z : Str) (n : ℕ) {w w' : ℕ} (h : w ≤ w') : Z.ck K n w ≤ Z.ck K n w' := by
  unfold Str.ck
  have := Z.ν_pos
  gcongr

theorem last_isS0 (h : IsS0 K Z n T s0) : ∃ w, s0 = Z.ck K n w ∧ s0 ≤ T ∧ T ≤ Z.ck K n (w + 2) := by
  obtain ⟨w, h1, h2, h3⟩ := h
  refine ⟨w - 1, h3, ?_, h2.trans (last_ck_mono K Z n (by omega))⟩
  rw [h3]
  exact (last_ck_mono K Z n (by omega)).trans h1.le

theorem last_new_card (P : Course (Pr n)) (s0 t : ℕ) (k : Fin n) :
    (Nt P t k \ Nt P s0 k).card ≤ plays P s0 t k := by
  classical
  refine card_le_card_of_surjOn (fun s => if h : k ∈ (P s).m then Sym2.Mem.other h else k) fun y hy => ?_
  simp only [coe_sdiff, Set.mem_sdiff, mem_coe, last_mem_Nt, not_exists, not_and] at hy
  obtain ⟨⟨s, hs, e⟩, h2⟩ := hy
  have hk : k ∈ (P s).m := by rw [e]; exact Sym2.mem_mk_left _ _
  refine ⟨s, ?_, ?_⟩
  · simp only [mem_coe, mem_filter, mem_Ico]
    exact ⟨⟨not_lt.1 fun h => h2 s h e, hs⟩, hk⟩
  · simp only [hk, dite_true]
    exact Sym2.congr_right.1 ((Sym2.other_spec hk).trans e)

/-- What is lost if `S` is replaced by `S^{fr}`. -/
theorem lastMu_le_add (hB : Basic K P T) (hn : 0 < n) (hs : s0 ≤ t) (ht : t < T) {k : Fin n}
    (hk : s(x, k) ∈ op P t) (θ : ℝ) (hθ : 0 ≤ θ) :
    lastMu K P s0 t x k ≤ 1 - St K P t x k + (θ + if θ * K.q n < plays P s0 t k then 1 else 0) := by
  have hq := last_q_pos K hn
  have h1 := hB.hyp t ht x k hk
  have h2 : K.hb (lam K P t x) ≤ 1 - St K P t x k := (le_max_left _ _).trans ((le_max_left _ _).trans h1)
  have h3 : K.η ≤ 1 - St K P t x k := (le_max_right _ _).trans h1
  split_ifs with h
  · linarith [lastMu_le K P s0 t x k, K.η_pos]
  rw [add_zero]
  refine max_le (max_le ?_ (by linarith)) (by linarith)
  have h4 : St K P t x k ≤ Sfr K P s0 t x k + θ := by
    have h5 : ((Nt P t k \ Nt P s0 k).card : ℝ) ≤ θ * K.q n :=
      le_trans (by exact_mod_cast last_new_card P s0 t k) (not_lt.1 h)
    have h6 : (Nt P t x ∩ Ot P t k).card ≤ (Nt P t x ∩ Ot P s0 k).card :=
      card_le_card (inter_subset_inter_left (last_Ot_anti P hs k))
    have h7 : (Nt P t k ∩ Ot P t x).card ≤ (Nt P s0 k ∩ Ou K P t x).card + (Nt P t k \ Nt P s0 k).card := by
      refine (card_le_card fun y hy => ?_).trans (card_union_le _ _)
      have hy := mem_inter.1 hy
      by_cases h' : y ∈ Nt P s0 k
      · exact mem_union_left _ (mem_inter.2 ⟨h', mem_union_left _ hy.2⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨hy.1, h'⟩)
    have h6' : ((Nt P t x ∩ Ot P t k).card : ℝ) ≤ (Nt P t x ∩ Ot P s0 k).card := by exact_mod_cast h6
    have h7' : ((Nt P t k ∩ Ot P t x).card : ℝ) ≤ (Nt P s0 k ∩ Ou K P t x).card + (Nt P t k \ Nt P s0 k).card := by
      exact_mod_cast h7
    have h8 : St K P t x k = (((Nt P t x ∩ Ot P t k).card : ℝ) + (Nt P t k ∩ Ot P t x).card) / K.q n := by
      rw [St, Sc]; push_cast; rfl
    rw [h8, Sfr, div_add' _ _ _ hq.ne']
    exact div_le_div_of_nonneg_right (by linarith) hq.le
  linarith

/-- A sum over the vertices `k` with `m = xk` has at most one term. -/
theorem last_one_play (m : Pr n) (x : Fin n) (p : Fin n → Prop) [DecidablePred p] [Decidable (∃ k, m = s(x, k) ∧ p k)] :
    ∑ k, (if m = s(x, k) then if p k then (1 : ℝ) else 0 else 0) ≤ if ∃ k, m = s(x, k) ∧ p k then 1 else 0 := by
  by_cases hx : x ∈ m
  · obtain ⟨k, rfl⟩ := Sym2.mem_iff_exists.1 hx
    have := lastRow_mk x (fun k => if p k then (1 : ℝ) else 0) k
    rw [lastRow] at this
    rw [this]
    by_cases h1 : p k
    · rw [ite_eq_left h1, ite_eq_left ⟨k, rfl, h1⟩]
    · rw [ite_eq_right h1]
      split_ifs <;> norm_num
  · have := lastRow_zero (fun k => if p k then (1 : ℝ) else 0) hx
    rw [lastRow] at this
    rw [this]
    split_ifs <;> norm_num

/-- The plays at `x` with a partner that was played often since `s0`. -/
theorem last_fast_count (hF : FastOk K Z P T) (hs0 : IsS0 K Z n T s0) (x : Fin n) :
    ∑ s ∈ Ico s0 T, ∑ k, (if (P s).m = s(x, k) then
      if 2 * Z.θ * K.q n < plays P s0 s k then (1 : ℝ) else 0 else 0) ≤ 3 * Z.σ * K.q n := by
  classical
  obtain ⟨w, rfl, h1, h2⟩ := last_isS0 hs0
  refine le_trans (sum_le_sum fun s _ => last_one_play (P s).m x _) ?_
  refine le_trans (le_of_eq ?_) (hF w x)
  rw [min_eq_right h2, sum_boole]

/-- Lemma 6(b) for one class and one cell. -/
theorem lastB (hn : 9 ≤ n) (hB : Basic K P T) (hF : FastOk K Z P T) (hs0 : IsS0 K Z n T s0) {J : Fin Z.M} {i : ℕ}
    {δ : ℝ} (hδ : 0 ≤ δ) (h2 : CalLe K P (lastTest s0 x (lastF2 K Z s0 x J i)) T (δ * n))
    (h3 : CalLe K P (lastTest s0 x (lastF3 K Z s0 x J i)) T (δ * n)) :
    -(2 * K.β * (2 * K.Λ + 3) * Z.ν ^ (1 / 4 : ℝ) + (1 + 2 * K.β) * δ) ≤
      (∑ t ∈ Ico s0 T, ∑ y ∈ clsSet K Z P s0 J, if s(x, y) ∈ (P t).free ∧ cl K Z.R P t x = i then
        1 - K.βn n * gs K P t * max (max (1 - Sfr K P s0 t x y) (K.hb (lam K P t x))) K.η else 0) / n := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hq := last_q_pos K hn0
  have hqq := last_q_sq K hn0
  have hβ := last_βn_nonneg K n
  have hθ : 0 < Z.θ := Real.rpow_pos_of_pos Z.ν_pos _
  have e2 := (abs_le.1 (last_c1 h2)).1
  have e3 := (abs_le.1 (last_c2 h3)).2
  rw [sum_sub_distrib] at e2
  rw [sum_sub_distrib, ← mul_sum] at e3
  -- the sum in question
  have hsum : (∑ t ∈ Ico s0 T, ∑ y ∈ clsSet K Z P s0 J, if s(x, y) ∈ (P t).free ∧ cl K Z.R P t x = i then
        1 - K.βn n * gs K P t * max (max (1 - Sfr K P s0 t x y) (K.hb (lam K P t x))) K.η else 0) =
      ∑ t ∈ Ico s0 T, (∑ k, if s(x, k) ∈ (P t).free then lastF2 K Z s0 x J i P t k else 0) -
        K.βn n * ∑ t ∈ Ico s0 T, gs K P t * ∑ k, if s(x, k) ∈ (P t).free then lastF3 K Z s0 x J i P t k else 0 := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [← mul_assoc, mul_sum, ← sum_sub_distrib]
    have : ∀ g : Fin n → ℝ, ∑ y ∈ clsSet K Z P s0 J, g y = ∑ y, if y ∈ clsSet K Z P s0 J then g y else 0 := by
      intro g; simp
    rw [this]
    refine sum_congr rfl fun k _ => ?_
    by_cases a1 : k ∈ clsSet K Z P s0 J <;> by_cases a2 : s(x, k) ∈ (P s).free <;>
      by_cases a3 : cl K Z.R P s x = i <;> simp [lastF2, lastF3, lastMu, a1, a2, a3]
  -- the plays
  have hplay : K.q n * ∑ s ∈ Ico s0 T, ∑ k, (if (P s).m = s(x, k) then lastF3 K Z s0 x J i P s k else 0) ≤
      ∑ s ∈ Ico s0 T, ((P s).free.card * ∑ k, if (P s).m = s(x, k) then lastF2 K Z s0 x J i P s k else 0) +
        K.q n * (2 * Z.θ * (K.Λ * K.q n) + 3 * Z.σ * K.q n) := by
    have a1 := last_play_count hB le_rfl (Ico s0 T) (fun s hs => (mem_Ico.1 hs).2) x
    have a2 := last_fast_count hF hs0 x
    have a3 : ∑ s ∈ Ico s0 T, (K.q n * ∑ k, (if (P s).m = s(x, k) then lastF3 K Z s0 x J i P s k else 0)) ≤
        ∑ s ∈ Ico s0 T, (((P s).free.card * ∑ k, if (P s).m = s(x, k) then lastF2 K Z s0 x J i P s k else 0) +
          K.q n * (2 * Z.θ * (∑ k, if (P s).m = s(x, k) then 1 else 0) +
            ∑ k, if (P s).m = s(x, k) then if 2 * Z.θ * K.q n < plays P s0 s k then 1 else 0 else 0)) := by
      refine sum_le_sum fun s hs => ?_
      obtain ⟨hs1, hs2⟩ := mem_Ico.1 hs
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun k _ => ?_
      by_cases hk : (P s).m = s(x, k)
      swap
      · simp [hk]
      simp only [hk, ite_true]
      have b1 : s(x, k) ∈ op P s := by rw [← hk]; exact hB.legal.maker_mem s hs2
      have b2 := lastMu_le_add hB hn0 hs1 hs2 b1 (2 * Z.θ) (by positivity)
      have b3 := hB.free_eq s hs2 x k hk
      have b4 : (0 : ℝ) ≤ if 2 * Z.θ * K.q n < plays P s0 s k then 1 else 0 := by split_ifs <;> norm_num
      revert b2 b4
      generalize (if 2 * Z.θ * K.q n < plays P s0 s k then (1 : ℝ) else 0) = b
      intro b2 b4
      unfold lastF2 lastF3
      split_ifs with b5
      · rw [b3]
        calc _ ≤ K.q n * (1 - St K P s x k + (2 * Z.θ + b)) := mul_le_mul_of_nonneg_left b2 hq.le
          _ = _ := by ring
      · rw [mul_zero, mul_zero, zero_add]
        positivity
    rw [mul_sum]
    refine a3.trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum]
    gcongr
  rw [hsum, le_div_iff₀ hn']
  have hσ0 : 0 < Z.σ := Real.rpow_pos_of_pos Z.ν_pos _
  have hσ : Z.σ ≤ Z.θ := Real.rpow_le_rpow_of_exponent_ge Z.ν_pos Z.ν_le (by norm_num)
  have hΛ := last_Λ_pos K
  have hβ' := last_βn_le K hn
  have e4 := mul_le_mul_of_nonneg_left e3 hβ
  have e5 : ∀ A : ℝ, K.βn n * (n / K.q n * A) = K.q n * A := fun A => by
    rw [← mul_assoc]
    congr 1
    field_simp
    linarith
  rw [mul_sub, e5] at e4
  have e6 : K.q n * (2 * Z.θ * (K.Λ * K.q n) + 3 * Z.σ * K.q n) ≤ 2 * K.β * (2 * K.Λ + 3) * Z.θ * n := by
    calc K.q n * (2 * Z.θ * (K.Λ * K.q n) + 3 * Z.σ * K.q n)
        = (K.q n * K.q n) * (2 * Z.θ * K.Λ + 3 * Z.σ) := by ring
      _ ≤ (2 * K.β * n) * (2 * Z.θ * K.Λ + 3 * Z.θ) := by
        rw [hqq]
        have := K.β_gt
        gcongr
      _ = _ := by ring
  have e7 : K.βn n * (δ * n) ≤ 2 * K.β * (δ * n) := by gcongr
  have e8 : Z.ν ^ (1 / 4 : ℝ) = Z.θ := rfl
  rw [e8]
  linarith

end TriangleGame
