module

public import TriangleGame.Board.LastStep
public import Mathlib.Algebra.BigOperators.Field

/-!
# Lemma 6 (`l:last`): the threats at `x` with frozen Maker neighbourhoods, with weights

This is the common part of (c) and (d).
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ} {K : Cst} {P : Course (Pr n)} {T t s0 : ℕ} {x : Fin n}

/-- The time at which `xy` is closed. -/
theorem last_exit (P : Course (Pr n)) (T : ℕ) (x y : Fin n) : ∃ r : ℕ, ∀ t ≤ T, t < r ↔ y ∈ Ot P t x := by
  classical
  by_cases h : ∃ s, y ∉ Ot P s x
  · refine ⟨Nat.find h, fun t _ => ?_⟩
    rw [Nat.lt_find_iff]
    exact ⟨fun h' => not_not.1 (h' t le_rfl), fun h' m hm => not_not.2 (last_Ot_anti P hm x h')⟩
  · push Not at h
    exact ⟨T + 1, fun t ht => ⟨fun _ => h t, fun _ => Nat.lt_succ_of_le ht⟩⟩

/-- Lemma 1 (`l:rep`) for the free claims at `x` in the turns of `A`, with Maker's graph of the time `s0`. -/
theorem last_rep (hB : Basic K P T) {ε : ℝ} (hN : NbhOk K ε P T) (hs0 : s0 ≤ T) {A : Finset ℕ} (hA : ∀ s ∈ A, s < T)
    (x : Fin n) (φ : Fin n → ℕ → ℝ) (hφ : ∀ y, Monotone (φ y)) (hφ' : ∀ y t, 0 ≤ φ y t ∧ φ y t ≤ 1) :
    ∑ s ∈ A, gs K P s * ∑ k, (if s(x, k) ∈ (P s).free then (∑ y ∈ Ot P s x, Dt K P s0 k y * φ y s) / n else 0) ≤
      ∑ s ∈ A, gs K P s * ∑ k, (if s(x, k) ∈ (P s).free then
        (∑ y ∈ Nt P s0 k ∩ Ot P s x, φ y s) / K.q n else 0) + K.C₀ * (ε * n) := by
  classical
  choose r hr using last_exit P T x
  have hC := last_C₀_pos K
  let t' : Fin n → ℕ := fun k => if h : ∃ s ∈ A, s(x, k) ∈ (P s).free then h.choose else 0
  have ht' : ∀ k, ∀ s ∈ A, s(x, k) ∈ (P s).free → s = t' k := fun k s hs hk => by
    have h : ∃ s ∈ A, s(x, k) ∈ (P s).free := ⟨s, hs, hk⟩
    have h1 : t' k = h.choose := dite_eq_left h
    rw [h1]
    exact last_closed_unique hB (hA s hs) (hA _ h.choose_spec.1) (last_free_cl hB (hA s hs) hk)
      (last_free_cl hB (hA _ h.choose_spec.1) h.choose_spec.2)
  have htT : ∀ k, t' k ≤ T := fun k => by
    by_cases h : ∃ s ∈ A, s(x, k) ∈ (P s).free
    · have h1 : t' k = h.choose := dite_eq_left h
      rw [h1]; exact (hA _ h.choose_spec.1).le
    · have h1 : t' k = 0 := dite_eq_right h
      rw [h1]; exact T.zero_le
  have h := hN r φ hφ hφ' (fun _ => s0) t' (fun _ => hs0) htT
  have e1 : ∀ k, (Nt P s0 k).filter (fun y => t' k < r y) = Nt P s0 k ∩ Ot P (t' k) x := fun k => by
    ext y; rw [mem_filter, mem_inter, hr y _ (htT k)]
  have e2 : ∀ k, univ.filter (fun y => t' k < r y) = Ot P (t' k) x := fun k => by
    ext y; rw [mem_filter, hr y _ (htT k)]; simp
  simp only [e1, e2] at h
  rw [← sub_le_iff_le_add', ← sum_sub_distrib]
  simp only [← mul_sub, ← sum_sub_distrib, mul_sum]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun k _ => ?_) (le_trans (le_of_eq (mul_sum _ _ _).symm)
    (mul_le_mul_of_nonneg_left h hC.le))
  refine le_trans (le_of_eq (sum_congr rfl fun s _ => ?_)) (last_sum_excl A (fun s => s(x, k) ∈ (P s).free)
    (fun s => gs K P s * ((∑ y ∈ Ot P s x, Dt K P s0 k y * φ y s) / n -
      (∑ y ∈ Nt P s0 k ∩ Ot P s x, φ y s) / K.q n)) (mul_nonneg hC.le (abs_nonneg _)) (fun s hs hk => ?_)
      fun s hs u hu h1 h2 => (ht' k s hs h1).trans (ht' k u hu h2).symm)
  · split_ifs <;> ring
  · have e := ht' k s hs hk
    calc _ ≤ gs K P s * |(∑ y ∈ Nt P s0 k ∩ Ot P s x, φ y s) / K.q n -
          (∑ y ∈ Ot P s x, Dt K P s0 k y * φ y s) / n| :=
        mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_abs_self _) (last_gs_nonneg K P s)
      _ ≤ K.C₀ * |(∑ y ∈ Nt P s0 k ∩ Ot P s x, φ y s) / K.q n -
          (∑ y ∈ Ot P s x, Dt K P s0 k y * φ y s) / n| :=
        mul_le_mul_of_nonneg_right (hB.gs_le s (hA s hs)) (abs_nonneg _)
      _ = _ := by rw [← e]

/-- The test `min(1, w(N_{s0}(k) ∩ O^u_t(x)) / (Λ q))` with weights `w`. -/
noncomputable def lastG (K : Cst) (P : Course (Pr n)) (s0 t : ℕ) (x : Fin n) (w : Fin n → ℝ) (k : Fin n) : ℝ :=
  min 1 ((∑ y ∈ Nt P s0 k ∩ Ou K P t x, w y) / (K.Λ * K.q n))

theorem lastG_abs_le (K : Cst) (P : Course (Pr n)) (s0 t : ℕ) (x : Fin n) {w : Fin n → ℝ} (hw : ∀ y, 0 ≤ w y)
    (k : Fin n) : |lastG K P s0 t x w k| ≤ 1 := by
  have hΛ := last_Λ_pos K
  unfold lastG
  rw [abs_of_nonneg (le_min zero_le_one (div_nonneg (sum_nonneg fun y _ => hw y) (by positivity)))]
  exact min_le_left _ _

theorem lastG_congr {P' : Course (Pr n)} (K : Cst) (hs : s0 ≤ t) (h : ∀ s < t, P s = P' s) (x : Fin n)
    (w : Fin n → ℝ) : lastG K P s0 t x w = lastG K P' s0 t x w := by
  funext k
  rw [lastG, lastG, last_Nt_congr fun s h' => h s (h'.trans_le hs), last_Ou_congr K h]

/-- The cut-off never takes effect. -/
theorem lastG_eq (hB : Basic K P T) (hn : 0 < n) (hs0 : s0 ≤ T) {w : Fin n → ℝ} (hw' : ∀ y, w y ≤ 1) (k : Fin n) :
    lastG K P s0 t x w k = (∑ y ∈ Nt P s0 k ∩ Ou K P t x, w y) / (K.Λ * K.q n) := by
  have hq := last_q_pos K hn
  have hΛ := last_Λ_pos K
  refine min_eq_right ((div_le_one (by positivity)).2 ?_)
  calc _ ≤ ∑ _y ∈ Nt P s0 k ∩ Ou K P t x, (1 : ℝ) := sum_le_sum fun y _ => hw' y
    _ = ((Nt P s0 k ∩ Ou K P t x).card : ℝ) := by simp
    _ ≤ (Nt P s0 k).card := by exact_mod_cast card_le_card inter_subset_left
    _ ≤ _ := hB.deg s0 hs0 k

/-- The movement of `lastG` on a pair `xk` that stays open. -/
theorem lastG_step (hB : Basic K P T) (hn : 0 < n) (hs : s0 ≤ t) (ht : t < T) {k : Fin n}
    (hk : s(x, k) ∈ op P (t + 1)) {w w' : Fin n → ℝ} {d : ℝ} (hw : ∀ y, 0 ≤ w y) (hw' : ∀ y, w y ≤ 1)
    (hd : ∀ y, 0 ≤ w' y - w y) (hd' : ∀ y, w' y - w y ≤ d) :
    |lastG K P s0 (t + 1) x w' k - lastG K P s0 t x w k| ≤
      d + if x ∈ served K P t then Θn n / (K.Λ * K.q n) else 0 := by
  have hq := last_q_pos K hn
  have hΛ := last_Λ_pos K
  have hΛq : 0 < K.Λ * K.q n := by positivity
  have h0 := last_Ou_step hB ht hk (last_Nt_mono P (hs.trans t.le_succ) k)
  have h5 : (if x ∈ served K P t then Θn n / (K.Λ * K.q n) else 0) =
      (if x ∈ served K P t then Θn n else 0) / (K.Λ * K.q n) := by split_ifs <;> simp
  unfold lastG
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), h5, ← sub_div, abs_div, abs_of_pos hΛq, div_le_iff₀ hΛq,
    add_mul, div_mul_cancel₀ _ hΛq.ne']
  have hd0 : 0 ≤ d := (hd x).trans (hd' x)
  have e1 : ∑ y ∈ Nt P s0 k ∩ Ou K P t x, w y =
      ∑ y ∈ Nt P s0 k ∩ Ou K P (t + 1) x, w y + ∑ y ∈ Nt P s0 k ∩ (Ou K P t x \ Ou K P (t + 1) x), w y := by
    rw [← sum_union]
    · rw [← inter_union_distrib_left, union_sdiff_of_subset (hB.ou_anti t ht x)]
    · exact disjoint_of_subset_left inter_subset_right
        (disjoint_of_subset_right inter_subset_right disjoint_sdiff)
  have e2 : ∑ y ∈ Nt P s0 k ∩ (Ou K P t x \ Ou K P (t + 1) x), w y ≤ if x ∈ served K P t then Θn n else 0 :=
    (sum_le_sum fun y _ => hw' y).trans (by simpa using h0)
  have e3 : 0 ≤ ∑ y ∈ Nt P s0 k ∩ (Ou K P t x \ Ou K P (t + 1) x), w y := sum_nonneg fun y _ => hw y
  have e4 : 0 ≤ ∑ y ∈ Nt P s0 k ∩ Ou K P (t + 1) x, (w' y - w y) := sum_nonneg fun y _ => hd y
  have e5 : ∑ y ∈ Nt P s0 k ∩ Ou K P (t + 1) x, (w' y - w y) ≤ d * (K.Λ * K.q n) := by
    calc _ ≤ ∑ _y ∈ Nt P s0 k ∩ Ou K P (t + 1) x, d := sum_le_sum fun y _ => hd' y
      _ = d * ((Nt P s0 k ∩ Ou K P (t + 1) x).card : ℝ) := by simp [mul_comm]
      _ ≤ d * (Nt P s0 k).card := by
        gcongr
        exact inter_subset_left
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB.deg s0 (hs.trans ht.le) k) hd0
  rw [sum_sub_distrib] at e4 e5
  rw [e1, abs_le]
  constructor <;> linarith

/-- The threats at `x` in the turns of `A` are at least as many as the free claims predict: (`B:C2`) for the test
`lastG` together with Lemma 1. -/
theorem last_threat (hB : Basic K P T) (hn : 9 ≤ n) {ε δ : ℝ} (hN : NbhOk K ε P T) (hs0 : s0 ≤ T)
    (ht : t ≤ T) {A : Finset ℕ} (hA : A ⊆ Ico s0 t) {φ : Fin n → ℕ → ℝ} (hφ : ∀ y, Monotone (φ y))
    (hφ' : ∀ y t, 0 ≤ φ y t ∧ φ y t ≤ 1) {f : Course (Pr n) → ℕ → Fin n → ℝ}
    (hf : ∀ s ∈ Ico s0 t, ∀ k, f P s k = if s ∈ A then lastG K P s0 s x (fun y => φ y s) k else 0)
    (h : CalLe K P (lastTest s0 x f) t (δ * n)) :
    K.βn n / n * ∑ s ∈ A, gs K P s * ∑ k, (if s(x, k) ∈ (P s).free then ∑ y ∈ Ot P s x, Dt K P s0 k y * φ y s
        else 0) ≤
      ∑ s ∈ A, ∑ k, (if (P s).m = s(x, k) then ∑ y ∈ Nt P s k ∩ Ot P s x, φ y s else 0) +
        K.βn n * (K.Λ * δ + K.C₀ * ε + 2 * K.Λ / Real.log n ^ 2) * n := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hq := last_q_pos K hn0
  have hqq := last_q_sq K hn0
  have hΛ := last_Λ_pos K
  have hβ := last_βn_nonneg K n
  have hAT : ∀ s ∈ A, s < T := fun s hs => (mem_Ico.1 (hA hs)).2.trans_le ht
  have h1 := last_rep hB hN hs0 hAT x φ hφ hφ'
  have h2 := (abs_le.1 (last_c2 h)).2
  -- the sums over all turns are sums over `A`
  have h3 : ∑ s ∈ Ico s0 t, (gs K P s * (∑ k, if s(x, k) ∈ (P s).free then f P s k else 0) -
      (n : ℝ) / K.q n * ∑ k, if (P s).m = s(x, k) then f P s k else 0) =
      (∑ s ∈ A, gs K P s * (∑ k, if s(x, k) ∈ (P s).free then (∑ y ∈ Nt P s0 k ∩ Ou K P s x, φ y s) else 0) -
      (n : ℝ) / K.q n * ∑ s ∈ A, ∑ k, if (P s).m = s(x, k) then (∑ y ∈ Nt P s0 k ∩ Ou K P s x, φ y s) else 0) /
        (K.Λ * K.q n) := by
    rw [mul_sum, ← sum_sub_distrib, sum_div]
    symm
    refine (sum_congr rfl fun s hs => ?_).trans (sum_subset hA fun s hs hs' => ?_)
    · rw [sub_div, mul_div_assoc, mul_div_assoc, sum_div, sum_div]
      congr 2
      · refine sum_congr rfl fun k _ => ?_
        rw [hf s (hA hs), ite_eq_left hs, lastG_eq hB hn0 hs0 fun y => (hφ' y s).2]
        split_ifs <;> simp
      · refine sum_congr rfl fun k _ => ?_
        rw [hf s (hA hs), ite_eq_left hs, lastG_eq hB hn0 hs0 fun y => (hφ' y s).2]
        split_ifs <;> simp
    · have : ∀ k, f P s k = 0 := fun k => by rw [hf s hs, ite_eq_right hs']
      simp [this]
  rw [h3, div_le_iff₀ (by positivity)] at h2
  -- the free claims
  have h4 : ∑ s ∈ A, gs K P s * ∑ k, (if s(x, k) ∈ (P s).free then
        (∑ y ∈ Nt P s0 k ∩ Ot P s x, φ y s) / K.q n else 0) ≤
      (∑ s ∈ A, gs K P s * ∑ k, (if s(x, k) ∈ (P s).free then ∑ y ∈ Nt P s0 k ∩ Ou K P s x, φ y s else 0)) /
        K.q n := by
    rw [sum_div]
    refine sum_le_sum fun s _ => ?_
    rw [mul_div_assoc, sum_div]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (last_gs_nonneg K P s)
    split_ifs
    · refine div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => (hφ' y s).1) hq.le
      exact inter_subset_inter_left subset_union_left
    · simp
  -- the plays
  have h5 : ∑ s ∈ A, ∑ k, (if (P s).m = s(x, k) then (∑ y ∈ Nt P s0 k ∩ Ou K P s x, φ y s) else 0) ≤
      ∑ s ∈ A, ∑ k, (if (P s).m = s(x, k) then ∑ y ∈ Nt P s k ∩ Ot P s x, φ y s else 0) +
        2 * K.q n / Real.log n ^ 2 * (K.Λ * K.q n) := by
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left
      (last_play_count hB ht A (fun s hs => (mem_Ico.1 (hA hs)).2) x) (by positivity)) _)
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    split_ifs
    · have a1 : Nt P s0 k ∩ Ou K P s x ⊆ (Nt P s k ∩ Ot P s x) ∪ (Ou K P s x \ Ot P s x) := fun y hy => by
        have hy := mem_inter.1 hy
        by_cases h' : y ∈ Ot P s x
        · exact mem_union_left _ (mem_inter.2 ⟨last_Nt_mono P (mem_Ico.1 (hA hs)).1 k hy.1, h'⟩)
        · exact mem_union_right _ (mem_sdiff.2 ⟨hy.2, h'⟩)
      have a2 := sum_le_sum_of_subset_of_nonneg a1 (f := fun y => φ y s) fun y _ _ => (hφ' y s).1
      have a3 : ∑ y ∈ Ou K P s x \ Ot P s x, φ y s ≤ 2 * K.q n / Real.log n ^ 2 :=
        (sum_le_sum fun y _ => (hφ' y s).2).trans (by simpa using hB.ou_card s (hAT s hs).le x)
      have a4 := sum_union_inter (s₁ := Nt P s k ∩ Ot P s x) (s₂ := Ou K P s x \ Ot P s x) (f := fun y => φ y s)
      have a5 : 0 ≤ ∑ y ∈ (Nt P s k ∩ Ot P s x) ∩ (Ou K P s x \ Ot P s x), φ y s :=
        sum_nonneg fun y _ => (hφ' y s).1
      linarith
    · simp
  generalize ∑ s ∈ A, ∑ k, (if (P s).m = s(x, k) then ∑ y ∈ Nt P s k ∩ Ot P s x, φ y s else 0) = M at h5 ⊢
  generalize ∑ s ∈ A, ∑ k, (if (P s).m = s(x, k) then (∑ y ∈ Nt P s0 k ∩ Ou K P s x, φ y s) else 0) = M' at h2 h5
  generalize ∑ s ∈ A, gs K P s * ∑ k, (if s(x, k) ∈ (P s).free then
        (∑ y ∈ Nt P s0 k ∩ Ot P s x, φ y s) / K.q n else 0) = G₁ at h1 h4
  generalize ∑ s ∈ A, gs K P s * ∑ k, (if s(x, k) ∈ (P s).free then ∑ y ∈ Nt P s0 k ∩ Ou K P s x, φ y s
    else 0) = G₂ at h2 h4
  have h6 : ∑ s ∈ A, gs K P s * ∑ k, (if s(x, k) ∈ (P s).free then (∑ y ∈ Ot P s x, Dt K P s0 k y * φ y s) / n
      else 0) = (∑ s ∈ A, gs K P s * ∑ k, (if s(x, k) ∈ (P s).free then ∑ y ∈ Ot P s x, Dt K P s0 k y * φ y s
      else 0)) / n := by
    rw [sum_div]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_div_assoc, sum_div]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [h6] at h1
  generalize ∑ s ∈ A, gs K P s * ∑ k, (if s(x, k) ∈ (P s).free then ∑ y ∈ Ot P s x, Dt K P s0 k y * φ y s
      else 0) = G₀ at h1 ⊢
  have e1 : K.βn n / n * G₀ ≤ K.βn n * (G₂ / K.q n + K.C₀ * (ε * n)) := by
    calc _ = K.βn n * (G₀ / n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans (by linarith)) hβ
  have e2 : K.βn n * (G₂ / K.q n) = K.q n / n * G₂ := by
    unfold Cst.βn; field_simp
  have e3 : K.q n / n * G₂ ≤ M' + K.βn n * (K.Λ * δ) * n := by
    have : K.q n / n * G₂ ≤ K.q n / n * ((n : ℝ) / K.q n * M' + δ * n * (K.Λ * K.q n)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine this.trans (le_of_eq ?_)
    unfold Cst.βn; field_simp
  have e4 : 2 * K.q n / Real.log n ^ 2 * (K.Λ * K.q n) = K.βn n * (2 * K.Λ / Real.log n ^ 2) * n := by
    unfold Cst.βn; field_simp
  rw [mul_add, e2] at e1
  rw [e4] at h5
  linarith

end TriangleGame
