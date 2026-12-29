module

public import TriangleGame.Board.RepRows

/-!
# From approximate rows to rows
-/

@[expose] public section

open Finset

namespace TriangleGame

/-- Proposition 10 (`p:rep`) of `part2/finite.tex`. Here `β' = 1 + β / 2`, `ζ = √(1 - 2/β')`. -/
theorem repair (h hb : ℝ → ℝ) (β C₀ η δ ζ : ℝ) (hβ : 2 < β) (hC : 0 < C₀) (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ)
    (hζ : ζ = √(1 - 2 / (1 + β / 2))) (hrow : RowAt h ζ δ)
    (hbh : ∀ x, 0 ≤ x → x ≤ 1 - ζ → hb x = h x)
    (hblip : ∀ x y, 0 ≤ x → 0 ≤ y → |hb x - hb y| ≤ |x - y|) (hb0 : ∀ x, 0 ≤ x → 0 ≤ hb x) :
    ∃ R₀ > 0, ∃ μ₀ > 0, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (s : Sys κ) (μ : ℝ), 0 < μ → μ ≤ μ₀ → R₀ ≤ s.R →
      s.Ok β C₀ η hb μ → ∀ J : κ, s.ehat (some J) ≤ √μ →
      ∀ i ∈ Icc 1 s.N, ∀ i' ∈ Icc 1 s.N, s.Compat none J i i' →
        s.S none J i i' + max (hb (s.lam none i)) (hb (s.lam (some J) i')) ≤ 1 - 7 / 8 * δ := by
  have b0 : 0 < 1 + β / 2 := by linarith
  have hb2 : 2 < 1 + β / 2 := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = β / (1 + β / 2) - 1 := ⟨_, rfl⟩
  have hβq : β = (1 + q) * (1 + β / 2) := by rw [hq]; field_simp; ring
  have hq0 : 0 < q := by
    rw [hq, sub_pos, one_lt_div b0]; linarith
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (δ / 24) (η * q / 4) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ δ / 24 := by rw [hε]; exact min_le_left _ _
  have hε2 : ε ≤ η * q / 4 := by rw [hε]; exact min_le_right _ _
  obtain ⟨M, hM⟩ : ∃ M, M = 2 + 2 / q := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨ν₀, hν₀⟩ : ∃ ν₀, ν₀ = min 1 (min (1 / M) (ε / (2 * C₀ * (5 + M)))) := ⟨_, rfl⟩
  have h0 : 0 < ν₀ := by rw [hν₀]; positivity
  refine ⟨2 * (C₀ + 2) / ε, by positivity, ν₀ ^ 4, by positivity, ?_⟩
  intro κ _ _ s μ hμ hμ₀ hR hok J hJ i hi i' hi' hc
  -- `ν` is the fourth root of `μ`.
  obtain ⟨ν, hν⟩ : ∃ ν, ν = √(√μ) := ⟨_, rfl⟩
  have hν0 : 0 < ν := by rw [hν]; positivity
  have hν2 : ν ^ 2 = √μ := by rw [hν, Real.sq_sqrt (Real.sqrt_nonneg μ)]
  have hν4 : ν ^ 4 = μ := by
    calc ν ^ 4 = (ν ^ 2) ^ 2 := by ring
      _ = μ := by rw [hν2, Real.sq_sqrt hμ.le]
  have hνν : ν ≤ ν₀ := by
    rw [← hν4] at hμ₀
    exact le_of_pow_le_pow_left₀ (by norm_num) h0.le hμ₀
  have hν1 : ν ≤ 1 := hνν.trans (by rw [hν₀]; exact min_le_left _ _)
  have hνM : ν ≤ 1 / M := hνν.trans (by rw [hν₀]; exact (min_le_right _ _).trans (min_le_left _ _))
  have hνε : ν ≤ ε / (2 * C₀ * (5 + M)) :=
    hνν.trans (by rw [hν₀]; exact (min_le_right _ _).trans (min_le_right _ _))
  have hR0 := hok.R_pos
  have herr : (C₀ + 2) / s.R + C₀ * (4 * ν + M * ν + ν ^ 2) ≤ ε := by
    have h1 : (C₀ + 2) / s.R ≤ ε / 2 := by
      rw [div_le_iff₀ hε0] at hR
      rw [div_le_iff₀ hR0]; linarith
    have h2 : C₀ * (4 * ν + M * ν + ν ^ 2) ≤ ε / 2 := by
      rw [le_div_iff₀ (by positivity)] at hνε
      have h3 : ν ^ 2 ≤ ν := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 hC.le
      linarith
    linarith
  have P : Rep.Hyp s (1 + β / 2) ν (M * ν) h hb β C₀ η ζ q ε :=
    { ok := by rw [hν4]; exact hok
      hN := (mem_Icc.1 hi).1.trans (mem_Icc.1 hi).2
      hb2 := hb2
      hq := hq0
      hβ := hβq
      hC := hC
      hη := hη
      hν := hν0
      hν1 := hν1
      hθ := by rw [hM]
      hθ1 := by rwa [le_div_iff₀ hM0, mul_comm] at hνM
      herr := herr
      hε := by linarith
      hζ0 := by rw [hζ]; positivity
      hζ := by
        rw [hζ, Real.sq_sqrt]
        have := (div_lt_one b0).2 hb2
        linarith
      hbh := hbh
      hblip := hblip
      hb0 := hb0 }
  have ha : s.ehat none ≤ ν ^ 2 := by
    refine hok.ehat_star.trans ?_
    rw [← hν4]
    exact pow_le_pow_of_le_one hν0.le hν1 (by norm_num)
  have := P.main hrow ha (by rw [hν2]; exact hJ) hi hi' hc
  linarith

end TriangleGame
