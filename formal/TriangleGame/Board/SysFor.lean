module

public import TriangleGame.Board.Flags
public import TriangleGame.Board.System
public import TriangleGame.Board.SysForSum
public import TriangleGame.Board.ErrLim

/-!
# The averages over the classes form a system (Section 7 of `part2/finite.tex`)
-/

@[expose] public section

open Finset

namespace TriangleGame

/-- There is a system with the parameter `μ` for the vertex `x`, and it describes `Z_t(x,y)` for most `y`. `J y` is
the class of `y`. -/
def SysFor {n : ℕ} (K : Cst) (Z : Str) (μ : ℝ) (P : Course (Pr n)) (T : ℕ) (x : Fin n) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (s : Sys κ) (J : Fin n → κ) (d : Fin n → ℝ),
    s.R = Z.R ∧ s.Ok K.β K.C₀ K.η K.hb μ ∧
    (∀ A, s.m A = ((univ.filter fun y => J y = A).card : ℝ) / n) ∧ (∀ y, 0 ≤ d y) ∧ ∑ y, d y ≤ μ * n ∧
    ∀ y, ∀ t ≤ T, s(x, y) ∈ op P t →
      cl K Z.R P t x ∈ Icc 1 s.N ∧ cl K Z.R P t y ∈ Icc 1 s.N ∧
      s.Compat none (J y) (cl K Z.R P t x) (cl K Z.R P t y) ∧
      Zt K P t x y ≤ s.S none (J y) (cl K Z.R P t x) (cl K Z.R P t y) +
        max (K.hb (s.lam none (cl K Z.R P t x))) (K.hb (s.lam (some (J y)) (cl K Z.R P t y))) + μ + d y

open SysForAux in
/-- Proposition `p:sys` for given constants: `g` is the quality of the classes at time `T`, and `θ` bounds the numbers
`ξ`, `ν^{1/4}`, `ε`, `1/n`. -/
theorem sysFor_of_smalls {n : ℕ} {K : Cst} {Z : Str} {C ε g θ μ : ℝ} {P : Course (Pr n)} {T s0 : ℕ} {x : Fin n}
    (hC : 0 ≤ C) (hB : Basic K P T) (hs : s0 ≤ T) (hL : LargeR K Z n) (hb1 : K.β ≤ K.βn n) (hb2 : K.βn n ≤ 4 * K.β)
    (hS : Smalls K Z n ε θ) (hR : Z.γ + 2 * Z.ν + 3 / n ≤ 1 / Z.R)
    (hμ : A₁ K C / Z.R + A₂ K C (Z.N K) * g + A₃ K C (Z.N K) Z.M * θ ≤ μ)
    (hlev : LevOk K ε P T) (hbulk : BulkOk K Z.R ε P T) (hpair : PairOk K ε P T) (hrep : SrepOk K Z.R C ε P T)
    (havg : AvgOk K Z g P T s0) (hc : Clean K Z P s0 x) (hl : LastOk K Z C ε P T s0 x)
    (hsup : SupOk K Z C ε P T s0 x) : SysFor K Z μ P T x := by
  have hnear := near_of_avgOk x.pos havg
  have hθ := hS.θ_nonneg
  have hτ : TauNear (cls K Z P s0) K Z P T := fun y y' h i hi => by
    linarith [(abs_le.1 (havg.tau y y' h i hi)).2]
  obtain ⟨d, hd0, hd, hdS⟩ := hrep
  obtain ⟨e, he0, he, heS⟩ := hsup
  have hd' : ∑ x, ∑ y, d x y ≤ (2 + C) * θ * n ^ 2 := by
    refine hd.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have := hS.ε
    have : 0 ≤ (1 + C) * θ := by positivity
    linarith
  have he' : ∑ y, e y ≤ (2 + C) * θ * n := by
    refine he.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h1 := hS.ε
    have h2 := hS.ξ
    have h3 := mul_le_mul_of_nonneg_left hS.ν' hC
    linarith
  have hok := tab_ok hB hs hL hb1 hb2 hτ hS hC hnear hlev hbulk hpair hd0 hd' hdS hc hl he0 he' heS havg.om_sum hμ
  refine ⟨Kp (cls K Z P s0), inferInstance, inferInstance, _, Jc (cls K Z P s0), dT x K Z P T s0 e, ?_, hok,
    fun A => rfl, dT_nonneg he0, sum_dT_le hB hC hθ hnear he' hμ, fun y t ht ho => ⟨?_, ?_, ?_, ?_⟩⟩
  · rfl
  · exact cl_mem hB Z ht x
  · exact cl_mem hB Z ht y
  · exact tab_compat hB hτ ((mem_row_none _ _).2 rfl) (mem_row_Jc _ _ y) ht
  · exact Zt_le hB hL hlev hS hC hnear.nonneg hμ ht (heS y t ht ho).1

open SysForAux Filter in
/-- What has to hold for the number of the vertices. -/
theorem sysFor_large (K : Cst) (R : ℕ) {θ : ℝ} (hθ : 0 < θ) : ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n ∧ 1 / (n : ℝ) ≤ θ ∧
    3 * (K.C₀ + 1) * K.q n * R ≤ n := by
  have hc := C₀_pos K
  have hβ := β_pos' K
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (1 / θ) ((3 * (K.C₀ + 1) * R) ^ 2 * (4 * K.β)))
  refine ⟨N₀ + 1, fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have h1 : max (1 / θ) ((3 * (K.C₀ + 1) * R) ^ 2 * (4 * K.β)) ≤ n :=
    hN₀.trans (by exact_mod_cast (by omega : N₀ ≤ n))
  refine ⟨hn0, ?_, ?_⟩
  · rw [div_le_iff₀ hn', mul_comm, ← div_le_iff₀ hθ]
    exact (le_max_left _ _).trans h1
  · refine le_of_sq_le_sq ?_ hn'.le
    have h2 := sets_q_sq_le K hn0
    calc (3 * (K.C₀ + 1) * K.q n * R) ^ 2 = (3 * (K.C₀ + 1) * R) ^ 2 * (K.q n : ℝ) ^ 2 := by ring
      _ ≤ (3 * (K.C₀ + 1) * R) ^ 2 * (4 * K.β * n) := by gcongr
      _ = (3 * (K.C₀ + 1) * R) ^ 2 * (4 * K.β) * n := by ring
      _ ≤ n * n := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans h1) hn'.le
      _ = _ := (sq _).symm

open SysForAux in
/-- Proposition 9 (`p:sys`), with the choice of the constants. -/
theorem sysFor (K : Cst) (C : ℝ) (CR : ℕ → ℝ) (Mf : ℕ → ℝ → ℕ) (hC : 0 < C) (hCR : ∀ R, 0 < CR R)
    (hM : ∀ R γ, 0 < Mf R γ) : ∀ μ > 0, ∀ ν₀ > 0, ∃ R₁ : ℕ, ∀ R ≥ R₁, ∃ Z : Str, Z.R = R ∧ Z.M = Mf R Z.γ ∧
    Z.ν ≤ ν₀ ∧ ∃ ε > 0, ∃ N₀, ∀ n ≥ N₀, ∀ (P : Course (Pr n)) (T s0 : ℕ), Basic K P T → LevOk K ε P T →
      BulkOk K R ε P T → PairOk K ε P T → SrepOk K R C ε P T → IsS0 K Z n T s0 →
      AvgOk K Z (CR R * (Z.γ + Z.ν) + ε) P T s0 → ∀ x, Clean K Z P s0 x → LastOk K Z C ε P T s0 x →
        SupOk K Z C ε P T s0 x → SysFor K Z μ P T x := by
  intro μ hμ ν₀ hν₀
  have hc := C₀_pos K
  have hβ := β_pos' K
  have hA₁ : 0 < A₁ K C := by unfold A₁; positivity
  refine ⟨⌈3 * A₁ K C / μ⌉₊ + 1, fun R hR => ?_⟩
  have hR0 : 0 < R := by omega
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR0
  have hR1 : A₁ K C / R ≤ μ / 3 := by
    have h1 : 3 * A₁ K C / μ ≤ R := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈3 * A₁ K C / μ⌉₊ ≤ R))
    rw [div_le_iff₀ hμ] at h1
    rw [div_le_iff₀ hR']
    linarith
  -- the quality of the classes
  set N : ℕ := ⌈K.T₁ * R⌉₊ with hN
  have hA₂ : 0 < A₂ K C N := by unfold A₂; positivity
  have hCR' := hCR R
  set γ : ℝ := min (1 / (4 * R)) (μ / (9 * A₂ K C N * CR R)) with hγ
  have hγ0 : 0 < γ := lt_min (by positivity) (by positivity)
  have hγ1 : A₂ K C N * (CR R * γ) ≤ μ / 9 := by
    have h1 : γ ≤ μ / (9 * A₂ K C N * CR R) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  -- the number of the classes, the flags, the windows
  have hM0 := hM R γ
  set M := Mf R γ
  have he : 0 < eB K := Real.exp_pos _
  have hA₃ : 0 < A₃ K C N M := by unfold A₃; positivity
  set θ : ℝ := μ / (3 * A₃ K C N M) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : A₃ K C N M * θ = μ / 3 := by rw [hθ]; field_simp
  set ν : ℝ := min (min ν₀ 1) (min (min (θ ^ 4) (1 / (16 * R))) (μ / (9 * A₂ K C N * CR R))) with hν
  have hν0 : 0 < ν := by
    refine lt_min (lt_min hν₀ one_pos) (lt_min (lt_min ?_ ?_) ?_) <;> positivity
  have hν1 : ν ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hν2 : ν ≤ θ ^ 4 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hν3 : ν ≤ 1 / (16 * R) := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hν4 : A₂ K C N * (CR R * ν) ≤ μ / 9 := by
    have h1 : ν ≤ μ / (9 * A₂ K C N * CR R) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hν5 : ν ^ (1 / 4 : ℝ) ≤ θ := by
    calc ν ^ (1 / 4 : ℝ) ≤ (θ ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hν0.le hν2 (by norm_num)
      _ = θ := by
        rw [← Real.rpow_natCast θ 4, ← Real.rpow_mul hθ0.le]
        norm_num
  let Z : Str := ⟨R, M, γ, θ, ν, hR0, hM0, hγ0, hθ0, hν0, hν1⟩
  set ε : ℝ := min θ (μ / (9 * A₂ K C N)) with hε
  have hε0 : 0 < ε := lt_min hθ0 (by positivity)
  have hε1 : A₂ K C N * ε ≤ μ / 9 := by
    have h1 : ε ≤ μ / (9 * A₂ K C N) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨N₀, hN₀⟩ := sysFor_large K R (θ := min θ (1 / (16 * R))) (lt_min hθ0 (by positivity))
  refine ⟨Z, rfl, rfl, (min_le_left _ _).trans (min_le_left _ _), ε, hε0, N₀, ?_⟩
  intro n hn P T s0 hB hlev hbulk hpair hrep hs0 havg x hcl hl hsup
  obtain ⟨hn0, hn1, hn2⟩ := hN₀ n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hsT : s0 ≤ T := by
    obtain ⟨w, h1, -, rfl⟩ := hs0
    refine le_trans (Nat.ceil_mono ?_) h1.le
    have : ((w - 1 : ℕ) : ℝ) ≤ w := by exact_mod_cast Nat.sub_le _ _
    have := Z.ν_pos
    gcongr
  refine sysFor_of_smalls (g := CR R * (Z.γ + Z.ν) + ε) (θ := θ) hC.le hB hsT hn2 ?_ ?_ ?_ ?_ ?_ hlev hbulk hpair hrep
    havg hcl hl hsup
  · unfold Cst.βn
    rw [le_div_iff₀ hn']
    exact sets_q_sq_ge K n
  · unfold Cst.βn
    rw [div_le_iff₀ hn']
    exact sets_q_sq_le K hn0
  · exact ⟨hε0.le, le_rfl, hν5, min_le_left _ _, hn1.trans (min_le_left _ _)⟩
  · change γ + 2 * ν + 3 / n ≤ 1 / R
    have h1 : γ ≤ 1 / (4 * R) := min_le_left _ _
    have h2 : 1 / (n : ℝ) ≤ 1 / (16 * R) := hn1.trans (min_le_right _ _)
    have h3 : (1 : ℝ) / (4 * R) = 4 * (1 / (16 * R)) := by field_simp; norm_num
    have h4 : (1 : ℝ) / R = 16 * (1 / (16 * R)) := by field_simp
    have h5 : (3 : ℝ) / n = 3 * (1 / n) := by ring
    have h6 : (0 : ℝ) < 1 / (16 * R) := by positivity
    linarith
  · change A₁ K C / R + A₂ K C N * (CR R * (γ + ν) + ε) + A₃ K C N M * θ ≤ μ
    rw [hθ1]
    have : A₂ K C N * (CR R * (γ + ν) + ε) = A₂ K C N * (CR R * γ) + A₂ K C N * (CR R * ν) + A₂ K C N * ε := by ring
    linarith

end TriangleGame
