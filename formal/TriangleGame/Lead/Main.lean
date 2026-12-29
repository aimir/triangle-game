module

public import TriangleGame.Lead.Star
public import TriangleGame.Lead.Levels
public import TriangleGame.Play.Statements

/-!
# `q*(n) - √(2n)` tends to infinity

Maker first gets many vertices with a large lead (`exists_leads`) and then plays the star at one of them (`star_win`).
-/

@[expose] public section

open Finset Erdos778 Filter

namespace TriangleGame

namespace Lead

variable {n q : ℕ}

/-- Maker's pairs are never loops. -/
theorem Force.noLoop {G : Pos n → Prop} {p : Pos n} (h : Force q G p) (hp : ∀ x, s(x, x) ∉ p.red) :
    Force q (fun p' => G p' ∧ ∀ x, s(x, x) ∉ p'.red) p := by
  induction h with
  | done h => exact .done ⟨h, hp⟩
  | threat h1 h2 h3 => exact .threat h1 h2 h3
  | move e he _ ih =>
    refine .move e he fun S hS hc => ih S hS hc fun x hx => ?_
    rw [Pos.play, mem_insert] at hx
    refine hx.elim (fun h => ?_) (hp x)
    subst h
    exact (mem_opn.1 he).1 rfl

/-- The neighbours of `x` have few Breaker pairs for some `x ∈ O`. -/
theorem exists_quiet {p : Pos n} {O : Finset (Fin n)} (hO : O.Nonempty) {D : ℕ} (hD : ∀ v, deg p.red v ≤ D) :
    ∃ x ∈ O, (cross p.blue (rest p x) (nbr p x) : ℝ) ≤ 2 * D * p.blue.card / O.card := by
  have h1 : ∑ x ∈ O, cross p.blue (rest p x) (nbr p x) ≤ 2 * D * p.blue.card := by
    calc ∑ x ∈ O, cross p.blue (rest p x) (nbr p x)
        ≤ ∑ x ∈ O, ∑ v ∈ nbr p x, deg p.blue v := by
          refine sum_le_sum fun x _ => ?_
          rw [cross_comm, cross_eq_sum]
          exact sum_le_sum fun v _ => card_le_card (filter_subset_filter _ (subset_univ _))
      _ ≤ ∑ x, ∑ v ∈ nbr p x, deg p.blue v := sum_le_sum_of_subset (subset_univ _)
      _ = ∑ v, deg p.red v * deg p.blue v := by
          simp only [nbr, sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun v _ => ?_
          rw [← sum_filter, sum_const, smul_eq_mul]
          congr 1
          exact congrArg card (filter_congr fun w _ => by rw [Sym2.eq_swap])
      _ ≤ ∑ v, D * deg p.blue v := sum_le_sum fun v _ => Nat.mul_le_mul_right _ (hD v)
      _ ≤ 2 * D * p.blue.card := by
          rw [← mul_sum]
          calc D * ∑ v, deg p.blue v ≤ D * (2 * p.blue.card) := Nat.mul_le_mul_left _ (sum_deg_le _)
            _ = _ := by ring
  have hO0 : (0 : ℝ) < O.card := by exact_mod_cast card_pos.2 hO
  refine exists_le_of_sum_le hO ?_
  rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hO0.ne']
  exact_mod_cast h1

/-- Maker wins if `n ≥ q²/2 - A q` and `q` is large. -/
theorem force_start (A : ℝ) : ∃ q₁ : ℕ, ∀ q ≥ q₁, ∀ n : ℕ, (q : ℝ) ^ 2 / 2 - A * q ≤ n →
    Force q (fun _ => False) (Pos.start n) := by
  obtain ⟨μ, hμ, D, q₀, h⟩ := exists_leads (A + 7)
  set C : ℝ := 8 * D / (10 * μ) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨max q₀ (max 576 (max ⌈6 * A⌉₊ (max ⌈(C + 1) ^ 2⌉₊ (10 + 2 * D ^ 2)))), fun q hq n hn => ?_⟩
  simp only [ge_iff_le, max_le_iff, Nat.ceil_le] at hq
  obtain ⟨hq0, hq1, hq2, hq3, hq4⟩ := hq
  have hq1' : (576 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq4' : (10 : ℝ) + 2 * D ^ 2 ≤ q := by exact_mod_cast hq4
  have hqpos : (0 : ℝ) < q := by linarith
  refine ((h q hq0 n (by nlinarith)).noLoop (by simp [Pos.start])).bind ?_
  rintro p ⟨⟨hred, hD, hreach, O, hOc, hO⟩, hloop⟩
  have hOpos : (0 : ℝ) < O.card := lt_of_lt_of_le (by positivity) hOc
  have hblue : (p.blue.card : ℝ) ≤ q ^ 2 / 20 := by
    have h1 : (p.blue.card : ℝ) + q * (Pos.start n).red.card ≤ (Pos.start n).blue.card + q * p.red.card := by
      exact_mod_cast hreach.card
    simp only [Pos.start, card_empty, Nat.cast_zero, mul_zero, add_zero, zero_add] at h1
    have h2 : (q : ℝ) * p.red.card ≤ q * (q / 20) := mul_le_mul_of_nonneg_left hred hqpos.le
    linarith
  obtain ⟨x, hx, hT⟩ := exists_quiet (card_pos.1 (by exact_mod_cast hOpos)) hD
  set m := √(q : ℝ) with hm
  have hm2 : m ^ 2 = q := Real.sq_sqrt hqpos.le
  have hm24 : 24 ≤ m := Real.le_sqrt_of_sq_le (by linarith)
  have hmC : C + 1 ≤ m := Real.le_sqrt_of_sq_le hq3
  have hm0 : 0 < m := by linarith
  refine star_win hm24 p x (hloop x) (T := D / (10 * μ) * q) (F := q ^ 2 / 10) (hT.trans ?_) ?_ ?_
  · rw [div_le_iff₀ hOpos]
    have h1 : D / (10 * μ) * q * (μ * q) ≤ D / (10 * μ) * q * O.card :=
      mul_le_mul_of_nonneg_left hOc (by positivity)
    have h2 : D / (10 * μ) * q * (μ * q) = 2 * D * (q ^ 2 / 20) := by field_simp; ring
    have h3 : 2 * (D : ℝ) * p.blue.card ≤ 2 * D * (q ^ 2 / 20) := mul_le_mul_of_nonneg_left hblue (by positivity)
    linarith
  · have h1 : (cross p.blue (rest p x) (rest p x) : ℝ) ≤ 2 * p.blue.card := by
      exact_mod_cast cross_le_two_mul fun _ _ _ _ h => h
    linarith
  · have h1 := hO x hx
    have h2 : 8 / m * (D / (10 * μ) * q) = C * m := by
      rw [← hm2, hC]
      field_simp
    have h3 : 32 / m ^ 2 * ((q : ℝ) ^ 2 / 10) = 16 / 5 * q := by
      rw [hm2]
      field_simp
      ring
    have h4 : (deg p.red x : ℝ) ≤ D := by exact_mod_cast hD x
    have h5 : (0 : ℝ) ≤ deg p.red x := Nat.cast_nonneg _
    have h6 : (deg p.red x : ℝ) ^ 2 ≤ D ^ 2 := by gcongr
    have h7 : (C + 1) * m ≤ q := by
      rw [← hm2, sq]
      exact mul_le_mul_of_nonneg_right hmC hm0.le
    rw [h2, h3, hm2]
    nlinarith

/-- One pair is no triangle. -/
theorem not_win_singleton (e : Sym2 (Fin n)) (blue : Finset (Sym2 (Fin n))) : ¬ Win n {e} blue := by
  rw [Win, not_not]
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 ht
  rw [SimpleGraph.fromEdgeSet_adj, coe_singleton, Set.mem_singleton_iff] at hab hac hbc
  exact hbc.2 (Sym2.congr_right.1 (hab.1.trans hac.1.symm))

/-- Breaker wins if he may claim everything in his first turn. -/
theorem not_makerWins_card (n : ℕ) : ¬ MakerWins n (boardEdges n).card := by
  unfold MakerWins BiasedFirstWins
  intro h
  change FirstWins n 1 _ (Win n) _ true ∅ ∅ at h
  by_cases h0 : boardEdges n \ ((∅ : Finset (Sym2 (Fin n))) ∪ ∅) = ∅
  · rw [firstWins_full h0] at h
    refine h ?_
    rw [graphOf, coe_empty, SimpleGraph.fromEdgeSet_empty]
    exact SimpleGraph.cliqueFree_bot (by norm_num)
  obtain ⟨k, hk⟩ : ∃ k, (boardEdges n).card = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h1 => h0 ?_
    rw [card_eq_zero.1 h1, empty_sdiff]
  have h1 : 1 ≤ (boardEdges n \ ((∅ : Finset (Sym2 (Fin n))) ∪ ∅)).card := card_pos.2 (nonempty_iff_ne_empty.2 h0)
  rw [show (boardEdges n).card = k + 1 from hk, firstWins_true h0, min_eq_left h1] at h
  obtain ⟨S, -, hS, h⟩ := h
  obtain ⟨e, rfl⟩ := card_eq_one.1 hS
  rw [empty_union] at h
  by_cases h2 : boardEdges n \ ({e} ∪ ∅) = ∅
  · exact not_win_singleton e _ ((firstWins_full h2 _ _).1 h)
  obtain _ | k := k
  · exact not_win_singleton e ∅ h
  rw [firstWins_false h2] at h
  have h3 := h _ subset_rfl (min_eq_right ((card_le_card sdiff_subset).trans hk.le)).symm
  refine not_win_singleton e _ ((firstWins_full ?_ _ _).1 h3)
  rw [empty_union, sdiff_eq_empty_iff_subset]
  intro x hx
  simp only [union_empty, mem_union, Finset.mem_sdiff]
  tauto

end Lead

open Lead

/-- Maker wins with every bias up to `√(2n) + A`, if `n` is large. -/
theorem maker_beyond_sqrt (A : ℝ) : ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℕ, (q : ℝ) ≤ √(2 * n) + A → MakerWins n q := by
  obtain ⟨q₁, h⟩ := force_start A
  set q₂ := max q₁ ⌈A⌉₊ with hq₂
  refine ⟨max 4 ⌈(q₂ : ℝ) ^ 2 / 2 - A * q₂⌉₊, fun n hn q hq => ?_⟩
  rw [ge_iff_le, max_le_iff, Nat.ceil_le] at hn
  obtain rfl | hq0 := Nat.eq_zero_or_pos q
  · exact makerWins_zero hn.1
  refine makerWins_of_force hq0 ?_
  obtain hlt | hle := lt_or_ge q q₂
  · exact (h q₂ (le_max_left _ _) n hn.2).anti hlt.le
  · refine h q ((le_max_left _ _).trans hle) n ?_
    have h1 : A ≤ q := Nat.ceil_le.1 ((le_max_right _ _).trans hle)
    have h2 : ((q : ℝ) - A) ^ 2 ≤ 2 * n := by
      rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * n)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [sq_nonneg A]

/-- `q*(n) - √(2n)` tends to infinity. -/
theorem qStar_sub_sqrt_tendsto : Tendsto (fun n : ℕ => (qStar n : ℝ) - √(2 * n)) atTop atTop := by
  rw [tendsto_atTop]
  intro A
  obtain ⟨N, hN⟩ := maker_beyond_sqrt A
  filter_upwards [eventually_ge_atTop N] with n hn
  have h1 : ¬ MakerWins n (qStar n) := Nat.sInf_mem (s := {q | ¬ MakerWins n q}) ⟨_, not_makerWins_card n⟩
  by_contra! h2
  exact h1 (hN n hn _ (by linarith))

end TriangleGame
