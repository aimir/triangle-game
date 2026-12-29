module

public import TriangleGame.Board.StratRules
public import TriangleGame.Board.TestFam50

/-!
# Breaker's strategy exists
-/

@[expose] public section

open Finset

namespace TriangleGame

/-- For large `n` there is a strategy that satisfies all rules in every turn in which no open pair has a large `Z`,
and whose free claims are calibrated for a given family of tests. -/
theorem strategy (K : Cst) (Z : Str) (fam : ∀ n, TestFam50 n) :
    ∃ N₀, ∀ n ≥ N₀, ∃ resp : Course (Pr n) → ℕ → Pr n → Turn (Pr n),
      (∀ e, Adapted fun P t => resp P t e) ∧ (∀ P t e, (resp P t e).m = e) ∧
      (∀ P t e, e ∈ op P t → (resp P t e).cl ⊆ (op P t).erase e) ∧
      ∀ P T, Follows (Erdos778.boardEdges n) resp P T →
        (∀ t < T, Small K P t → TurnOk K P t ∧ StrTurn K Z P t) ∧
        (Core K P T → (fam n).Cal K P T) := by
  obtain ⟨N₀, hN⟩ := strat_large K Z
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨hn0, hq0, hj, hc, hnum⟩ := hN n hn
  have hβ : 0 < K.β := by linarith [K.β_gt]
  have hη := K.η_pos
  have hC : 0 < K.C₀ := by rw [Cst.C₀]; positivity
  obtain ⟨rule, hA, hr1, hr2, hcal⟩ := calibration' (Erdos778.boardEdges n) (fam n).F (fun i => (fam n).w i / 50)
    (fun i => by have := (fam n).w_pos i; positivity)
    (by simp only [div_eq_mul_inv, ← sum_mul]; have := (fam n).w_sum; linarith)
    (fam n).bdd (fam n).adapted (jn n) n (K.q n) hj hn0 hq0 K.C₀ hC
  refine ⟨stratResp K Z rule, stratResp_adapted K Z rule hA, fun _ _ _ => rfl, fun P t e _ =>
    stratTurn_cl_sub K Z _ _ _ _ _ t e (hr1 P t), fun P T hF => ?_⟩
  -- the rules in a turn in which no open pair has a large `Z`
  have hthr : ∀ t < T, Small K P t → ((thr P t).card : ℝ) ≤ (1 - K.η) * K.q n := fun t ht hS =>
    strat_thr_le hq0 hS (hF t ht).1
  have hq0' : (0 : ℝ) < K.q n := by exact_mod_cast hq0
  have hrules : ∀ t < T, Small K P t → TurnOk K P t ∧ StrTurn K Z P t ∧ ((op P (t + 1)).Nonempty →
      (P t).free = rule P t ((op P t).erase (P t).m \ thr P t) (P t).free.card) := fun t ht hS => by
    refine strat_rules hr1 hr2 hc hnum (hF t ht).2 (hF t ht).1
      (fun s hs => strat_not_isDiag (hF s (hs.trans ht)).1) ?_
    have h1 := hthr t ht hS
    have h2 : ((thr P t).card : ℝ) ≤ K.q n := by nlinarith
    exact_mod_cast h2
  refine ⟨fun t ht hS => ⟨(hrules t ht hS).1, (hrules t ht hS).2.1⟩, fun hP i t ht => ?_⟩
  -- the calibration of the free claims
  have hne : ∀ t < T, (op P (t + 1)).Nonempty := fun t ht => hP.ne.mono (strat_op_anti P ht)
  have hcl : ∀ t < T, (P t).pre ⊆ (P t).cl := fun t ht => by
    rw [(hP.turn t ht).cl_eq]; exact subset_union_left
  have hL : Legal (Erdos778.boardEdges n) P T := by
    refine ⟨fun t ht => (hF t ht).1, fun t ht => ?_, fun t ht => ?_⟩
    · exact ((hP.turn t ht).free_sub.trans sdiff_subset).trans (hcl t ht)
    · have h := stratTurn_cl_sub K Z (op P t) (redAt P t) (load K P t)
        (fun w => IsFast K Z (Function.update P t ⟨(P t).m, ∅, ∅, ∅⟩) w t)
        (fun w x => Z.ck K n w ≤ t ∧ ¬ Clean K Z P (Z.ck K n w) x) t (P t).m (hr1 P t)
      exact (congrArg Turn.cl (hF t ht).2).subset.trans h
  have hf : ∀ t < T, K.η * K.q n ≤ (P t).free.card ∧ (P t).free.card ≤ K.q n := fun t ht => by
    have h1 := hthr t ht (hP.small t ht)
    have h2 := (hP.turn t ht).free_card (hne t ht)
    have h3 : ((P t).free.card : ℝ) + (thr P t).card = K.q n := by exact_mod_cast h2
    exact ⟨by linarith, by omega⟩
  have hw : (fam n).w i / 100 = (fam n).w i / 50 / 2 := by ring
  rw [hw]
  refine hcal P T hL hP.ne (fun t ht => ?_) (fun t ht => ?_) i t ht
  · obtain ⟨h1, h2⟩ := hf t ht
    have h3 : (0 : ℝ) < (P t).free.card := lt_of_lt_of_le (by positivity) h1
    refine ⟨by exact_mod_cast h3, h2, ?_⟩
    rw [gw, Cst.C₀, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 := strat_q_sq K n
    calc (n : ℝ) * (K.η * K.β) = K.η * (K.β * n) := by ring
      _ ≤ K.η * (K.q n : ℝ) ^ 2 := by gcongr
      _ = K.q n * (K.η * K.q n) := by ring
      _ ≤ K.q n * (P t).free.card := by gcongr
      _ = 1 * (K.q n * (P t).free.card) := (one_mul _).symm
  · refine ⟨(op P t).erase (P t).m \ thr P t, fun e he => ?_, sdiff_subset,
      (hrules t ht (hP.small t ht)).2.2 (hne t ht)⟩
    have he' : e ∈ op P (t + 1) := he
    rw [strat_op_succ] at he'
    simp only [mem_sdiff, mem_insert, not_or] at he'
    exact mem_sdiff.2 ⟨mem_erase.2 ⟨he'.2.1, he'.1⟩, fun h =>
      he'.2.2 (hcl t ht ((hP.turn t ht).thr_sub h))⟩

/-- Maker does not play the last pair of a triangle: it was a threat in the turn of the second pair. -/
theorem strat_no_last {n : ℕ} {K : Cst} {P : Course (Pr n)} {T : ℕ} (h : ∀ t < T, TurnOk K P t) {i j k : ℕ}
    (hij : i < j) (hjk : j < k) (hk : k < T) {u v w : Fin n} (hi : (P i).m = s(u, v)) (hj : (P j).m = s(v, w))
    (hk' : (P k).m = s(u, w)) : False := by
  have h1 : s(w, u) ∈ op P k := by
    have := (h k hk).maker_mem
    rwa [hk', Sym2.eq_swap] at this
  have h2 : s(w, u) ∈ thr P j := mem_filter.2 ⟨strat_op_anti P hjk.le h1, w, v, u, by rw [hj, Sym2.eq_swap], rfl,
    mem_image.2 ⟨i, mem_range.2 hij, by rw [hi, Sym2.eq_swap]⟩⟩
  have h3 := strat_op_anti P (Nat.succ_le_of_lt hjk) h1
  rw [Nat.succ_eq_add_one, strat_op_succ, (h j (hjk.trans hk)).cl_eq] at h3
  exact (mem_sdiff.1 h3).2 (mem_insert_of_mem (mem_union_left _ ((h j (hjk.trans hk)).thr_sub h2)))

/-- All threats are answered, so there is no triangle. -/
theorem cliqueFree_of_turnOk {n : ℕ} (K : Cst) (P : Course (Pr n)) (T : ℕ) (h : ∀ t < T, TurnOk K P t) :
    (Erdos778.graphOf (redAt P T)).CliqueFree 3 := by
  intro S hS
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 hS
  rw [SimpleGraph.fromEdgeSet_adj] at hab hac hbc
  obtain ⟨⟨i, hi, hi'⟩, nab⟩ := And.imp_left (fun h => mem_image.1 (mem_coe.1 h)) hab
  obtain ⟨⟨j, hj, hj'⟩, nac⟩ := And.imp_left (fun h => mem_image.1 (mem_coe.1 h)) hac
  obtain ⟨⟨k, hk, hk'⟩, nbc⟩ := And.imp_left (fun h => mem_image.1 (mem_coe.1 h)) hbc
  rw [mem_range] at hi hj hk
  have e1 : i ≠ j := by rintro rfl; exact nbc (Sym2.congr_right.1 (hi'.symm.trans hj'))
  have e2 : i ≠ k := by
    rintro rfl; exact nac (Sym2.congr_right.1 ((Sym2.eq_swap.trans hi'.symm).trans hk'))
  have e3 : j ≠ k := by rintro rfl; exact nab (Sym2.congr_left.1 (hj'.symm.trans hk'))
  have s1 := hi'.trans Sym2.eq_swap
  have s2 := hj'.trans Sym2.eq_swap
  have s3 := hk'.trans Sym2.eq_swap
  obtain h1 | h1 := e1.lt_or_gt <;> obtain h2 | h2 := e2.lt_or_gt <;> obtain h3 | h3 := e3.lt_or_gt
  · exact strat_no_last h h1 h3 hk s1 hj' hk'
  · exact strat_no_last h h2 h3 hj hi' hk' hj'
  · omega
  · exact strat_no_last h h2 h1 hj s3 s1 s2
  · exact strat_no_last h h1 h2 hk s2 hi' s3
  · omega
  · exact strat_no_last h h3 h2 hi hj' s3 hi'
  · exact strat_no_last h h3 h1 hi hk' s2 s1

end TriangleGame
