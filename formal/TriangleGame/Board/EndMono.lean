module

public import TriangleGame.Board.SysFor

/-!
# The predicates for large sets are monotone in the errors, and the last step of the conclusion
-/

@[expose] public section

open Finset

namespace TriangleGame.EndPart

variable {n : ℕ} {K : Cst} {Z : Str} {P : Course (Pr n)} {T s0 : ℕ}

theorem levOk_mono {ε ε' : ℝ} (h : ε ≤ ε') (H : LevOk K ε P T) : LevOk K ε' P T :=
  fun x t ht => (H x t ht).trans h

theorem nbhOk_mono {ε ε' : ℝ} (h : ε ≤ ε') (H : NbhOk K ε P T) : NbhOk K ε' P T :=
  fun r φ h1 h2 t t' h3 h4 => (H r φ h1 h2 t t' h3 h4).trans (by gcongr)

theorem bulkOk_mono {R : ℕ} {ε ε' : ℝ} (h : ε ≤ ε') (H : BulkOk K R ε P T) : BulkOk K R ε' P T :=
  fun X Y s hs i j => ⟨(H X Y s hs i j).1.trans (by gcongr), (H X Y s hs i j).2.trans (by gcongr)⟩

theorem pairOk_mono {ε ε' : ℝ} (h : ε ≤ ε') (H : PairOk K ε P T) : PairOk K ε' P T :=
  fun X Y tx ht => (H X Y tx ht).trans (by gcongr)

theorem srepOk_mono {R : ℕ} {C C' ε ε' : ℝ} (hC : C ≤ C') (h : ε ≤ ε') (H : SrepOk K R C ε P T) :
    SrepOk K R C' ε' P T := by
  obtain ⟨d, h1, h2, h3⟩ := H
  exact ⟨d, h1, h2.trans (by gcongr), fun x y t ht ho => (h3 x y t ht ho).trans (by gcongr)⟩

theorem lastOk_mono {C C' ε ε' : ℝ} {x : Fin n} (hC : C ≤ C') (h : ε ≤ ε') (H : LastOk K Z C ε P T s0 x) :
    LastOk K Z C' ε' P T s0 x where
  a y t ht := (H.a y t ht).trans (by gcongr)
  b J i hi := le_trans (by
    have := Real.rpow_nonneg Z.ν_pos.le (1 / 4 : ℝ)
    gcongr) (H.b J i hi)
  c J i hi := le_trans (by gcongr) (H.c J i hi)
  d J t ht := (H.d J t ht).trans (by
    have : 0 ≤ ∑ y ∈ clsSet K Z P s0 J, om P s0 T y := sum_nonneg fun y _ => by unfold om; positivity
    gcongr)

theorem supOk_mono {C C' ε ε' : ℝ} {x : Fin n} (hC : C ≤ C') (h : ε ≤ ε') (H : SupOk K Z C ε P T s0 x) :
    SupOk K Z C' ε' P T s0 x := by
  obtain ⟨e, h1, h2, h3⟩ := H
  have := Z.ν_pos.le
  refine ⟨e, h1, h2.trans (by gcongr), fun y t ht ho => ?_⟩
  obtain ⟨h4, h5⟩ := h3 y t ht ho
  exact ⟨h4.trans (by gcongr), fun h6 => (h5 h6).trans (by gcongr)⟩

theorem C₀_pos (K : Cst) : 0 < K.C₀ := by
  have := K.β_gt
  have := K.η_pos
  unfold Cst.C₀
  positivity

theorem q_pos (K : Cst) (hn : 0 < n) : 0 < K.q n := by
  have := K.β_gt
  have : (0 : ℝ) < n := by exact_mod_cast hn
  exact Nat.ceil_pos.2 (Real.sqrt_pos.2 (by positivity))

theorem ck_mono (Z : Str) (K : Cst) (n : ℕ) : Monotone (Z.ck K n) := fun a b h => by
  have := Z.ν_pos.le
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  exact Nat.ceil_mono (by gcongr)

/-- Every time `T > 0` has a checkpoint `s⁰`, and `s⁰ ≤ T`. -/
theorem exists_isS0 (K : Cst) (Z : Str) (hn : 0 < n) (hT : 0 < T) : ∃ s0 ≤ T, IsS0 K Z n T s0 := by
  have hq : (0 : ℝ) < K.q n := by exact_mod_cast q_pos K hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hν := Z.ν_pos
  have hex : ∃ w, T ≤ Z.ck K n w := by
    obtain ⟨w, hw⟩ := exists_nat_ge ((T : ℝ) / (Z.ν * n * K.q n))
    refine ⟨w, ?_⟩
    rw [div_le_iff₀ (by positivity)] at hw
    have : (T : ℝ) ≤ Z.ck K n w := (hw.trans (by ring_nf; rfl)).trans (Nat.le_ceil _)
    exact_mod_cast this
  classical
  have h0 : Z.ck K n 0 = 0 := by simp [Str.ck]
  have h1 := Nat.find_spec hex
  have h2 : Nat.find hex ≠ 0 := fun h => by rw [h, h0] at h1; omega
  obtain ⟨w, hw⟩ := Nat.exists_eq_succ_of_ne_zero h2
  have h3 : Z.ck K n w < T := not_le.1 (Nat.find_min hex (by omega))
  rw [hw] at h1
  exact ⟨_, ((ck_mono Z K n (Nat.sub_le w 1)).trans h3.le), w, h3, h1, rfl⟩

/-- At the start all pairs have a small `Z`. -/
theorem Zt_zero (K : Cst) (P : Course (Pr n)) (x y : Fin n) : Zt K P 0 x y ≤ 1 / 2 := by
  have h := K.hb_le 0 le_rfl
  simp [Zt, Zg, Sc, Nb, redAt] at h ⊢
  exact h

theorem small_zero (K : Cst) (P : Course (Pr n)) : Small K P 0 := fun x y _ => by
  linarith [Zt_zero K P x y, K.δ_pos, K.δ_le]

/-- A sum over the vertices, sorted by classes. -/
theorem sum_cls {κ : Type} [Fintype κ] [DecidableEq κ] (hn : 0 < n) (J : Fin n → κ) (m : κ → ℝ)
    (hm : ∀ A, m A = ((univ.filter fun y => J y = A).card : ℝ) / n) (f : κ → ℝ) :
    ∑ y, f (J y) = (∑ A, m A * f A) * n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← sum_fiberwise univ J fun y => f (J y), sum_mul]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_congr rfl (g := fun _ => f A) fun y hy => by rw [(mem_filter.1 hy).2], sum_const, nsmul_eq_mul, hm]
  field_simp

/-- A large set contains a vertex with two small errors. -/
theorem exists_good (hn : 0 < n) {μ δ c : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) (hc : √μ + 32 / δ * μ < c)
    (d e : Fin n → ℝ) (hd : ∀ y, 0 ≤ d y) (he : ∀ y, 0 ≤ e y) (hds : ∑ y, d y ≤ μ * n) (hes : ∑ y, e y ≤ μ * n)
    (Y : Finset (Fin n)) (hY : c * n ≤ Y.card) : ∃ y ∈ Y, e y ≤ √μ ∧ d y ≤ δ / 32 := by
  by_contra! hcon
  have hs : 0 < √μ := Real.sqrt_pos.2 hμ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (Y.card : ℝ) ≤ ∑ y ∈ Y, (e y / √μ + d y * (32 / δ)) := by
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine sum_le_sum fun y hy => ?_
    have h2 : 0 ≤ e y / √μ := div_nonneg (he y) hs.le
    have h3 : 0 ≤ d y * (32 / δ) := mul_nonneg (hd y) (by positivity)
    rcases le_or_gt (e y) √μ with h | h
    · have h4 := hcon y hy h
      have : 1 ≤ d y * (32 / δ) := by
        rw [mul_div_assoc', le_div_iff₀ hδ]
        linarith
      linarith
    · have : 1 ≤ e y / √μ := by rw [le_div_iff₀ hs]; linarith
      linarith
  have h2 : ∑ y ∈ Y, (e y / √μ + d y * (32 / δ)) ≤ ∑ y, (e y / √μ + d y * (32 / δ)) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ =>
      add_nonneg (div_nonneg (he y) hs.le) (mul_nonneg (hd y) (by positivity))
  rw [sum_add_distrib (s := univ), ← sum_div, ← sum_mul] at h2
  have h3 : (∑ y, e y) / √μ ≤ √μ * n := by
    rw [div_le_iff₀ hs]
    calc _ ≤ μ * n := hes
      _ = √μ * n * √μ := by nlinarith [Real.mul_self_sqrt hμ.le]
  have h4 : (∑ y, d y) * (32 / δ) ≤ μ * n * (32 / δ) := by gcongr
  have h5 := mul_lt_mul_of_pos_right hc hn'
  linarith

/-- The last step of the conclusion: the system at `x` contradicts the many partners with a large `Z`. The
hypothesis `hrep` is the conclusion of `repair` for this system. -/
theorem sysFor_absurd {μ R₀ : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hμδ : μ ≤ K.δ / 32)
    (hμc : √μ + 32 / K.δ * μ < K.δ * K.ρ / 160) (hq : 2 / (K.q n : ℝ) < K.δ / 16) (hR : R₀ ≤ Z.R)
    (hrep : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (s : Sys κ), R₀ ≤ s.R →
      s.Ok K.β K.C₀ K.η K.hb μ → ∀ J : κ, s.ehat (some J) ≤ √μ →
      ∀ i ∈ Icc 1 s.N, ∀ i' ∈ Icc 1 s.N, s.Compat none J i i' →
        s.S none J i i' + max (K.hb (s.lam none i)) (K.hb (s.lam (some J) i')) ≤ 1 - 7 / 8 * K.δ)
    {x : Fin n} (H : SysFor K Z μ P T x) (Y : Finset (Fin n)) (hY : K.δ * K.ρ / 160 * n ≤ Y.card)
    (hYZ : ∀ y ∈ Y, ∃ t ≤ T, s(x, y) ∈ op P t ∧ 1 - 3 / 4 * K.δ - 2 / K.q n ≤ Zt K P t x y) : False := by
  obtain ⟨κ, _, _, s, J, d, hsR, hOk, hm, hd, hds, hS⟩ := H
  have hes : ∑ y, s.ehat (some (J y)) ≤ μ * n := by
    rw [sum_cls hn J s.m hm fun A => s.ehat (some A)]
    exact mul_le_mul_of_nonneg_right hOk.ehat_sum n.cast_nonneg
  obtain ⟨y, hy, h1, h2⟩ := exists_good hn hμ K.δ_pos hμc d (fun y => s.ehat (some (J y))) hd
    (fun y => hOk.ehat_nonneg _) hds hes Y hY
  obtain ⟨t, ht, ho, hZ⟩ := hYZ y hy
  obtain ⟨h3, h4, h5, h6⟩ := hS y t ht ho
  have h7 := hrep κ s (hsR ▸ hR) hOk (J y) h1 _ h3 _ h4 h5
  linarith

end TriangleGame.EndPart
