module

public import TriangleGame.Board.LastW

/-!
# Lemma 6(d) (`l:last`): the open pairs at `x` with the weights `W`
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ} {K : Cst} {Z : Str} {P : Course (Pr n)} {T t s0 : ℕ} {x : Fin n}

/-- The threats of a play `xk` are closed. -/
theorem last_threat_closed (hB : Basic K P T) (ht : t < T) {k : Fin n} (hk : (P t).m = s(x, k)) :
    Disjoint (Ot P (t + 1) x) (Nt P t k ∩ Ot P t x) := by
  rw [disjoint_left]
  intro y hy hy'
  obtain ⟨h1, h2⟩ := mem_inter.1 hy'
  have h3 : s(x, y) ∈ thr P t := mem_filter.2 ⟨last_mem_Ot.1 h2, x, k, y, hk, rfl, last_mem_Nb.1 h1⟩
  have h4 : s(x, y) ∈ (P t).cl := by
    rw [(hB.turn t ht).cl_eq]
    exact mem_union_left _ ((hB.turn t ht).thr_sub h3)
  exact (mem_sdiff.1 (last_mem_Ot.1 hy)).2 (mem_biUnion.2 ⟨t, mem_range.2 t.lt_succ_self, mem_insert_of_mem h4⟩)

/-- One turn: the threats lower the weight of the open pairs at `x`, the free claims raise it. -/
theorem last_phi_step (hB : Basic K P T) (hn : 9 ≤ n) (hs0 : s0 ≤ T) (ht : t < T) (J : Fin Z.M) :
    ∑ y ∈ Ot P (t + 1) x, lastWt K Z P s0 (t + 1) x J y - ∑ y ∈ Ot P t x, lastWt K Z P s0 t x J y ≤
      K.βn n / n * (gs K P t * ∑ k, if s(x, k) ∈ (P t).free then
        ∑ y ∈ Ot P t x, Dt K P s0 k y * lastWt K Z P s0 t x J y else 0) -
      ∑ k, (if (P t).m = s(x, k) then ∑ y ∈ Nt P t k ∩ Ot P t x, lastWt K Z P s0 t x J y else 0) +
      K.B ^ 2 * K.q n / n * lastU P t x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hw := lastWt_nonneg K Z P s0 t x J
  have hsub := last_Ot_anti P t.le_succ x
  -- the pairs that are closed
  have h1 : ∑ y ∈ Ot P (t + 1) x, lastWt K Z P s0 t x J y +
      ∑ k, (if (P t).m = s(x, k) then ∑ y ∈ Nt P t k ∩ Ot P t x, lastWt K Z P s0 t x J y else 0) ≤
        ∑ y ∈ Ot P t x, lastWt K Z P s0 t x J y := by
    by_cases hx : x ∈ (P t).m
    · obtain ⟨k, hk⟩ := Sym2.mem_iff_exists.1 hx
      have := lastRow_mk x (fun k => ∑ y ∈ Nt P t k ∩ Ot P t x, lastWt K Z P s0 t x J y) k
      rw [lastRow, ← hk] at this
      rw [this, ← sum_union (last_threat_closed hB ht hk)]
      exact sum_le_sum_of_subset_of_nonneg (union_subset hsub inter_subset_right) fun y _ _ => hw y
    · have := lastRow_zero (fun k => ∑ y ∈ Nt P t k ∩ Ot P t x, lastWt K Z P s0 t x J y) hx
      rw [lastRow] at this
      rw [this, add_zero]
      exact sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hw y
  -- the growth of the weights
  have h2 : ∑ y ∈ Ot P (t + 1) x, (lastWt K Z P s0 (t + 1) x J y - lastWt K Z P s0 t x J y) ≤
      ∑ y ∈ Ot P t x, (lastWt K Z P s0 t x J y * lastInc K P s0 t x y + lastInc K P s0 t x y ^ 2) := by
    refine (sum_le_sum fun y _ => ?_).trans (sum_le_sum_of_subset_of_nonneg hsub fun y _ _ =>
      add_nonneg (mul_nonneg (hw y) (lastInc_nonneg K P s0 t x y)) (sq_nonneg _))
    unfold lastWt
    split_ifs
    · exact lastE_step' hB hn hs0 ht x y
    · rw [sub_zero, zero_mul, zero_add]; exact sq_nonneg _
  have h3 : ∑ y ∈ Ot P t x, lastWt K Z P s0 t x J y * lastInc K P s0 t x y =
      K.βn n / n * (gs K P t * ∑ k, if s(x, k) ∈ (P t).free then
        ∑ y ∈ Ot P t x, Dt K P s0 k y * lastWt K Z P s0 t x J y else 0) := by
    simp only [lastInc, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [mul_sum, mul_sum]
      exact sum_congr rfl fun y _ => by ring
    · simp
  have h4 : ∑ y ∈ Ot P t x, lastInc K P s0 t x y ^ 2 ≤ K.B ^ 2 * K.q n / n * lastU P t x := by
    have hU := lastU_nonneg P t x
    have hUq : lastU P t x ≤ K.q n := last_free_turn hB ht x
    calc _ ≤ ∑ _y ∈ Ot P t x, (K.B / n * lastU P t x) ^ 2 := sum_le_sum fun y _ =>
          pow_le_pow_left₀ (lastInc_nonneg K P s0 t x y) (lastInc_le hB hn hs0 ht x y) 2
      _ = (Ot P t x).card * (K.B / n * lastU P t x) ^ 2 := by simp
      _ ≤ n * (K.B / n * lastU P t x) ^ 2 := by
        gcongr
        simpa using card_le_univ (Ot P t x)
      _ = K.B ^ 2 / n * lastU P t x * lastU P t x := by field_simp
      _ ≤ K.B ^ 2 / n * lastU P t x * K.q n := by gcongr
      _ = _ := by ring
  rw [sum_sub_distrib] at h2
  rw [sum_add_distrib, h3] at h2
  linarith

/-- The weight of the open pairs at `x` does not grow since `s0`. -/
theorem last_phi (hB : Basic K P T) (hn : 9 ≤ n) {ε δ : ℝ} (hN : NbhOk K ε P T) (hs : s0 ≤ t) (ht : t ≤ T)
    {J : Fin Z.M} (h : CalLe K P (lastTest s0 x (lastF5 K Z s0 x J)) t (δ * n)) :
    ∑ y ∈ Ot P t x, lastWt K Z P s0 t x J y ≤ ∑ y ∈ Ot P s0 x, lastWt K Z P s0 s0 x J y +
      (K.βn n * (K.Λ * δ + K.C₀ * ε + 2 * K.Λ / Real.log n ^ 2) + K.B ^ 2 * K.q n / n) * n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs0 := hs.trans ht
  have hsT : ∀ s ∈ Ico s0 t, s < T := fun s hs => (mem_Ico.1 hs).2.trans_le ht
  have h1 := last_threat hB hn hN hs0 ht (A := Ico s0 t) subset_rfl
    (φ := fun y s => lastWt K Z P s0 (min s T) x J y)
    (fun y s u hsu => lastWt_mono K Z P s0 (min_le_min_right T hsu) x J y)
    (fun y s => ⟨lastWt_nonneg K Z P s0 _ x J y, lastWt_le hB hn hs0 (min_le_right _ _) x J y⟩)
    (fun s hs k => by rw [ite_eq_left hs, min_eq_left (hsT s hs).le, lastF5]) h
  have h2 : ∑ y ∈ Ot P t x, lastWt K Z P s0 t x J y - ∑ y ∈ Ot P s0 x, lastWt K Z P s0 s0 x J y ≤
      ∑ s ∈ Ico s0 t, (K.βn n / n * (gs K P s * ∑ k, if s(x, k) ∈ (P s).free then
          ∑ y ∈ Ot P s x, Dt K P s0 k y * lastWt K Z P s0 (min s T) x J y else 0) -
        ∑ k, (if (P s).m = s(x, k) then ∑ y ∈ Nt P s k ∩ Ot P s x, lastWt K Z P s0 (min s T) x J y else 0) +
        K.B ^ 2 * K.q n / n * lastU P s x) := by
    rw [← sum_Ico_sub (fun s => ∑ y ∈ Ot P s x, lastWt K Z P s0 s x J y) hs]
    refine sum_le_sum fun s hs => ?_
    rw [min_eq_left (hsT s hs).le]
    exact last_phi_step hB hn hs0 (hsT s hs) J
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at h2
  have h3 : K.B ^ 2 * K.q n / n * ∑ s ∈ Ico s0 t, lastU P s x ≤ K.B ^ 2 * K.q n / n * n :=
    mul_le_mul_of_nonneg_left (last_free_count hB ht _ (fun s hs => (mem_Ico.1 hs).2) x) (by positivity)
  rw [add_mul]
  linarith

/-- The claims at the partner `y` since `s0` are not contained in `W^{fr}`. -/
theorem last_Wt_le (hB : Basic K P T) (hn : 9 ≤ n) (hs : s0 ≤ t) (ht : t ≤ T) (y : Fin n) :
    Wt K P t x y ≤ Real.exp K.B * lastE K P s0 t x y + Real.exp K.B * K.B * om P s0 T y := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hC := last_C₀_pos K
  have hβ := last_βn_nonneg K n
  have hs0 := hs.trans ht
  have hom : 0 ≤ om P s0 T y := by unfold om; positivity
  have e1 : Real.exp K.B * lastE K P s0 t x y = Real.exp (K.βn n * lastQ K P s0 t x y) := by
    rw [lastE, ← Real.exp_add]; congr 1; ring
  have h1 : ∑ z, (Dt K P t y z - Dt K P s0 y z) ≤ K.C₀ * (n * om P s0 T y) := by
    calc _ ≤ ∑ z, (if z ∈ Ot P s0 y \ Ot P T y then K.C₀ else 0) := sum_le_sum fun z _ => ?_
      _ = _ := by rw [om, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]; field_simp
    split_ifs with hz
    · linarith [last_Dt_le hB ht y z, last_Dt_nonneg K P s0 y z]
    · rw [last_Dt_sub K P hs]
      refine (sum_eq_zero fun u hu => ite_eq_right fun h => hz ?_).le
      obtain ⟨hu1, hu2⟩ := mem_Ico.1 hu
      have hu3 := hu2.trans_le ht
      have h2 := hB.legal.free_sub u hu3 h
      refine mem_sdiff.2 ⟨last_Ot_anti P hu1 y (last_mem_Ot.2 (mem_of_mem_erase (hB.legal.cl_sub u hu3 h2))), ?_⟩
      intro h3
      exact (mem_sdiff.1 (last_mem_Ot.1 h3)).2 (mem_biUnion.2 ⟨u, mem_range.2 hu3, mem_insert_of_mem h2⟩)
  have h2 : Qt K P t x y - lastQ K P s0 t x y ≤ K.C₀ ^ 2 * om P s0 T y := by
    rw [Qt, lastQ, ← sub_div, ← sum_sub_distrib, div_le_iff₀ hn']
    calc _ ≤ ∑ z, K.C₀ * (Dt K P t y z - Dt K P s0 y z) := sum_le_sum fun z _ => by
          rw [← mul_sub]
          exact mul_le_mul_of_nonneg_right (last_Dt_le hB ht x z) (sub_nonneg.2 (last_Dt_mono K P hs y z))
      _ = K.C₀ * ∑ z, (Dt K P t y z - Dt K P s0 y z) := (mul_sum _ _ _).symm
      _ ≤ K.C₀ * (K.C₀ * (n * om P s0 T y)) := mul_le_mul_of_nonneg_left h1 hC.le
      _ = _ := by ring
  have h3 : Wt K P t x y ≤ Real.exp K.B := by
    refine Real.exp_le_exp.2 (le_trans ?_ (last_βC K hn))
    exact mul_le_mul_of_nonneg_left (last_Q_le hB hn0 ht ht x y) hβ
  have h4 := last_exp_sub (K.βn n * lastQ K P s0 t x y) (K.βn n * Qt K P t x y)
  have h5 : K.βn n * Qt K P t x y - K.βn n * lastQ K P s0 t x y ≤ K.B * om P s0 T y := by
    rw [← mul_sub]
    calc _ ≤ K.βn n * (K.C₀ ^ 2 * om P s0 T y) := mul_le_mul_of_nonneg_left h2 hβ
      _ = K.βn n * K.C₀ ^ 2 * om P s0 T y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (last_βC K hn) hom
  have h6 : 0 ≤ K.B * om P s0 T y := mul_nonneg (last_B_pos K).le hom
  have h7 : Real.exp (K.βn n * Qt K P t x y) * (K.βn n * Qt K P t x y - K.βn n * lastQ K P s0 t x y) ≤
      Real.exp K.B * (K.B * om P s0 T y) :=
    (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right h3 h6)
  rw [e1, mul_assoc]
  have h8 : Wt K P t x y = Real.exp (K.βn n * Qt K P t x y) := rfl
  linarith

/-- Lemma 6(d) for one class and one time `t ≥ s0`. -/
theorem lastD (hB : Basic K P T) (hn : 9 ≤ n) {ε δ : ℝ} (hN : NbhOk K ε P T) (hc : Clean K Z P s0 x)
    (hs : s0 ≤ t) (ht : t ≤ T) {J : Fin Z.M}
    (h : CalLe K P (lastTest s0 x (lastF5 K Z s0 x J)) t (δ * n)) :
    ∑ y ∈ clsSet K Z P s0 J ∩ Ot P t x, Wt K P t x y ≤ (clsSet K Z P s0 J).card + Z.ξ * n +
      Real.exp K.B * K.B * ∑ y ∈ clsSet K Z P s0 J, om P s0 T y +
      Real.exp K.B * (K.βn n * (K.Λ * δ + K.C₀ * ε + 2 * K.Λ / Real.log n ^ 2) + K.B ^ 2 * K.q n / n) * n := by
  have hom : ∀ y, 0 ≤ om P s0 T y := fun y => by unfold om; positivity
  have hB0 := last_B_pos K
  have h1 := last_phi hB hn hN hs ht h
  have e : ∀ u, ∑ y ∈ Ot P u x, lastWt K Z P s0 u x J y = ∑ y ∈ clsSet K Z P s0 J ∩ Ot P u x, lastE K P s0 u x y :=
    fun u => by
      unfold lastWt
      rw [← sum_filter, filter_mem_eq_inter, inter_comm]
  rw [e, e] at h1
  have h2 : ∑ y ∈ clsSet K Z P s0 J ∩ Ot P t x, Wt K P t x y ≤
      Real.exp K.B * ∑ y ∈ clsSet K Z P s0 J ∩ Ot P t x, lastE K P s0 t x y +
        Real.exp K.B * K.B * ∑ y ∈ clsSet K Z P s0 J, om P s0 T y := by
    refine (sum_le_sum fun y _ => last_Wt_le hB hn hs ht y).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
    exact sum_le_sum_of_subset_of_nonneg inter_subset_left fun y _ _ => hom y
  have h3 : Real.exp K.B * ∑ y ∈ clsSet K Z P s0 J ∩ Ot P s0 x, lastE K P s0 s0 x y ≤
      (clsSet K Z P s0 J).card + Z.ξ * n := by
    refine le_trans (le_of_eq ?_) (hc.f3 J s0 le_rfl)
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [lastE, ← Real.exp_add, Wt]
    congr 1
    rw [add_sub_cancel]
    rfl
  have h4 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos K.B).le
  rw [mul_add, ← mul_assoc] at h4
  linarith

end TriangleGame
