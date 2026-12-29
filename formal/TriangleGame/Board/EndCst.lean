module

public import TriangleGame.Board.Cst
public import TriangleGame.Board.System

/-!
# The choice of the constants that do not depend on `n`
-/

@[expose] public section

namespace TriangleGame.EndPart

theorem hfun_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ hfun x := by
  unfold hfun
  have := mul_nonneg h0 (sub_nonneg.2 h1)
  linarith

theorem hfun_le (x : ℝ) : hfun x ≤ 1 / 2 := by
  unfold hfun
  nlinarith [sq_nonneg (x - 1 / 2)]

theorem hfun_lip {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    |hfun x - hfun y| ≤ |x - y| := by
  have h : hfun x - hfun y = (x - y) * ((1 - x - y) / 2) := by unfold hfun; ring
  rw [h, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)

/-- For every `ε > 0` there are constants with `(1 + ρ) √β < √2 + ε`, to which Theorem 2 of the text applies. -/
theorem exists_cst (hrow : RowTheorem hfun) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Cst, ∃ ζ : ℝ, ζ = √(1 - 2 / (1 + K.β / 2)) ∧ RowAt hfun ζ K.δ ∧
      (∀ x, 0 ≤ x → x ≤ 1 - ζ → K.hb x = hfun x) ∧ (1 + K.ρ) * √K.β < √2 + ε := by
  obtain ⟨t, ht0, ht1, ht2⟩ : ∃ t > 0, t ≤ 1 / 2 ∧ t ≤ ε / 4 :=
    ⟨min (1 / 2) (ε / 4), by positivity, min_le_left _ _, min_le_right _ _⟩
  have hu : 2 / (1 + (2 + t) / 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hu0 : 0 < 2 / (1 + (2 + t) / 2) := by positivity
  set ζ := √(1 - 2 / (1 + (2 + t) / 2)) with hζ
  have hζ0 : 0 < ζ := Real.sqrt_pos.2 (by linarith)
  have hζ1 : ζ < 1 := by rw [hζ, Real.sqrt_lt' one_pos]; linarith
  obtain ⟨δ, hδ, hR⟩ := hrow ζ hζ0
  have hmin : ∀ x, 0 ≤ x → 0 ≤ min x (1 - ζ / 2) ∧ min x (1 - ζ / 2) ≤ 1 := fun x hx =>
    ⟨le_min hx (by linarith), (min_le_right _ _).trans (by linarith)⟩
  refine ⟨{ β := 2 + t, ρ := t, δ := min δ (1 / 2), η := min (3 / 32) (ζ / 8)
            hb := fun x => hfun (min x (1 - ζ / 2))
            β_gt := by linarith
            ρ_pos := ht0
            ρ_lt := by linarith
            δ_pos := by positivity
            δ_le := min_le_right _ _
            η_pos := by positivity
            η_le := (min_le_left _ _).trans (by norm_num)
            hb_nonneg := fun x hx => hfun_nonneg (hmin x hx).1 (hmin x hx).2
            hb_le := fun x _ => hfun_le _
            hb_lip := fun x y hx hy => (hfun_lip (hmin x hx).1 (hmin x hx).2 (hmin y hy).1 (hmin y hy).2).trans ?_
            hb_ge := fun x hx => ?_ }, ζ, hζ, ?_, ?_, ?_⟩
  · simpa using abs_min_sub_min_le_max x (1 - ζ / 2) y (1 - ζ / 2)
  · have h1 : 1 / 4 ≤ min x (1 - ζ / 2) := le_min hx (by linarith)
    have h2 : min x (1 - ζ / 2) ≤ 1 - ζ / 2 := min_le_right _ _
    set a := min x (1 - ζ / 2)
    unfold hfun
    rcases le_total a (3 / 4) with h | h
    · refine (min_le_left _ _).trans ?_
      nlinarith
    · refine (min_le_right _ _).trans ?_
      nlinarith
  · intro Ω _ _ m hm h1 a b ha hb hab hba h2 h3
    have := hR Ω m hm h1 a b ha hb hab hba h2 h3
    dsimp only
    linarith [min_le_left δ (1 / 2)]
  · intro x _ hx
    dsimp only
    rw [min_eq_left (by linarith)]
  · dsimp only
    have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have h3 : 1 ≤ √(2 : ℝ) := Real.one_le_sqrt.2 (by norm_num)
    have h4 : √(2 : ℝ) ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h5 : √(2 + t) ≤ √2 + t / 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    calc (1 + t) * √(2 + t) ≤ (1 + t) * (√2 + t / 2) := by gcongr
      _ < √2 + ε := by nlinarith

/-- `(1 + ρ) q ≤ (√2 + ε) √n` for large `n`. -/
theorem q_bound (K : Cst) {ε : ℝ} (h : (1 + K.ρ) * √K.β < √2 + ε) :
    ∃ N₀, ∀ n ≥ N₀, (1 + K.ρ) * K.q n ≤ (√2 + ε) * √n := by
  have hρ := K.ρ_pos
  have hβ := K.β_gt
  set g := √2 + ε - (1 + K.ρ) * √K.β with hg
  have hg0 : 0 < g := by linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (((1 + K.ρ) / g) ^ 2)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : (1 + K.ρ) / g ≤ √n := Real.le_sqrt_of_sq_le (hN.trans (by exact_mod_cast hn))
  rw [div_le_iff₀ hg0] at h1
  have h2 : (K.q n : ℝ) ≤ √K.β * √n + 1 := by
    rw [← Real.sqrt_mul (by linarith)]
    exact (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  calc (1 + K.ρ) * K.q n ≤ (1 + K.ρ) * (√K.β * √n + 1) := by gcongr
    _ ≤ (√2 + ε) * √n := by rw [hg] at h1; linarith

end TriangleGame.EndPart
