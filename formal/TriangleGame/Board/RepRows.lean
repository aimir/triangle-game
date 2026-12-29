module

public import TriangleGame.Board.RepLevel

/-!
# From approximate rows to rows: (R3), (R4) and the inequality of the row theorem
-/

@[expose] public section

open Finset MeasureTheory

namespace TriangleGame.Rep

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- What we use about the row of `a` up to the cell `i₀` with the last state `f`. The function `c` says in which
block `(K, i, j)` a level is. -/
structure IsRep (s : Sys κ) (b ν θ : ℝ) (h : ℝ → ℝ) (a : Option κ) (i₀ : ℕ) (f : Option κ → ℝ)
    (r : Row (Option κ)) (c : ℝ → κ × ℕ × ℕ) : Prop where
  valid : r.Valid h (wt s b)
  D_end : r.D (wt s b) r.x = DD s b ν a i₀
  H_end : r.H r.x = f
  mem : ∀ t ∈ Set.Ico 0 r.x, c t ∈ blocks s ν a i₀
  k_eq : ∀ t ∈ Set.Ico 0 r.x, r.k t = some (c t).1
  E_eq : ∀ t ∈ Set.Ico 0 r.x, r.E t = DD s b ν (some (c t).1) ((c t).2.2 - 1)
  G_eq : ∀ t ∈ Set.Ico 0 r.x, r.G t = GG s ν θ (some (c t).1) (c t).2.2
  mono : ∀ t ∈ Set.Ico 0 r.x, ∀ u ∈ Set.Ico 0 t, (c u).2.1 ≤ (c t).2.1

namespace Hyp

variable {s : Sys κ} {b ν θ : ℝ} {h hb : ℝ → ℝ} {β C₀ η ζ q ε : ℝ} (P : Hyp s b ν θ h hb β C₀ η ζ q ε)

include P

/-- The row of a good `a` up to any cell, with any last state below `HH`. -/
theorem exists_rep [Nonempty κ] {a : Option κ} {i₀ : ℕ} {f : Option κ → ℝ} (hi₀ : i₀ ≤ s.N)
    (ha : s.ehat a ≤ ν ^ 2) (hf0 : ∀ ω, 0 ≤ f ω) (hf : ∀ ω, f ω ≤ HH s ν θ a i₀ ω) (hf1 : f none = 1) :
    ∃ r c, IsRep s b ν θ h a i₀ f r c ∧ r.x ≤ 1 - ζ ∧ r.x ≤ s.lam a i₀ ∧
      (1 ≤ i₀ → s.lam a i₀ - ε ≤ r.x) := by
  obtain ⟨n, c, e⟩ := exists_isEnum (s := s) (ν := ν) a i₀
  have hx : (mkRow s b ν θ n c a f).x ∈ Set.Icc 0 (mkRow s b ν θ n c a f).x := ⟨P.x_nonneg, le_rfl⟩
  have hcl : cl s n c a i₀ (mkRow s b ν θ n c a f).x = i₀ :=
    ite_eq_right (fun h0 => absurd (P.ix_end (f := f) (c := c) (n := n) (a := a) le_rfl) (ne_of_lt h0))
  have h1 := P.level_le (f := f) e hx
  have h2 := P.le_level (f := f) e ha hx
  rw [hcl] at h1 h2
  refine ⟨mkRow s b ν θ n c a f, fun t => c (ix s n c a t), ⟨P.valid e hi₀ ha hf0 hf hf1, P.D_end e, P.H_end,
    fun t ht => e.mem _ (P.ix_lt ht), fun t ht => k_eq (P.ix_lt ht), fun t ht => E_eq (P.ix_lt ht),
    fun t ht => G_eq (P.ix_lt ht), fun t ht u hu => e.mono _ _ (Steps.idx_mono hu.2.le) (P.ix_lt ht)⟩,
    P.level_bound e hi₀ ha hf0 hf hf1, h1, fun h3 => h2 (mem_Icc.2 ⟨h3, hi₀⟩)⟩

omit [DecidableEq κ] in
theorem τ_mono' (a : Option κ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ s.N) : s.τ a i ≤ s.τ a j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (P.ok.τ_mono a (j + 1) (mem_Icc.2 ⟨by omega, hj⟩))

omit [DecidableEq κ] in
/-- The times of a play in a cell up to `i` (first half of (order) in the proof of `p:rep`). -/
theorem τ_block {a : Option κ} {i₀ i : ℕ} {x : κ × ℕ × ℕ} (hx : x ∈ blocks s ν a i₀) (hxi : x.2.1 ≤ i)
    (hi : i ∈ Icc 1 s.N) : s.τ (some x.1) (x.2.2 - 1) ≤ s.τ a (i - 1) + 3 / s.R := by
  obtain ⟨h1, h2, -, h4⟩ := mem_blocks.1 hx
  rw [mem_Icc] at h1 hi
  have h5 := (P.ok.compat a x.1 x.2.1 (mem_Icc.2 ⟨h1.1, by omega⟩) x.2.2 h2 h4).2
  have h6 := P.τ_mono' a hxi hi.2
  have h7 := P.ok.τ_step a i (mem_Icc.2 hi)
  have h8 : 3 / s.R = 1 / s.R + 2 / s.R := by ring
  linarith

omit [DecidableEq κ] in
theorem order {a : Option κ} {i₀ : ℕ} (hi₀ : i₀ ≤ s.N) {x y : κ × ℕ × ℕ} (hx : x ∈ blocks s ν a i₀)
    (hy : y ∈ blocks s ν a i₀) (hxy : x.2.1 ≤ y.2.1) :
    s.τ (some x.1) (x.2.2 - 1) ≤ s.τ (some y.1) y.2.2 + 5 / s.R := by
  obtain ⟨h1, h2, -, h4⟩ := mem_blocks.1 hy
  have hi : y.2.1 ∈ Icc 1 s.N := by rw [mem_Icc] at h1 ⊢; omega
  have h5 := (P.ok.compat a y.1 y.2.1 hi y.2.2 h2 h4).1
  have h6 := P.τ_block hx hxy hi
  have h7 : 5 / s.R = 1 / s.R + 3 / s.R + 1 / s.R := by ring
  have h8 : 0 ≤ 1 / s.R := by have := P.ok.R_pos; positivity
  linarith

omit [DecidableEq κ] P in
theorem ip_comm (m u v : Option κ → ℝ) : ip m u v = ip m v u :=
  sum_congr rfl fun ω _ => by ring

/-- (R1)-(R3): the partner states are last states of rows of good classes. -/
theorem isRow [Nonempty κ] {a : Option κ} {i₀ : ℕ} {f : Option κ → ℝ} (hi₀ : i₀ ≤ s.N)
    {r : Row (Option κ)} {c : ℝ → κ × ℕ × ℕ} (hr : IsRep s b ν θ h a i₀ f r c) : r.IsRow h (wt s b) where
  toValid := hr.valid
  partner := by
    intro t ht
    obtain ⟨-, h2, h3, -⟩ := mem_blocks.1 (hr.mem t ht)
    obtain ⟨r', c', h4, -⟩ := P.exists_rep (a := some (c t).1) (i₀ := (c t).2.2 - 1)
      (f := GG s ν θ (some (c t).1) (c t).2.2) (by have := (mem_Icc.1 h2).2; omega) (good_of_not_bad h3)
      (GG_nonneg _ _) (fun ω => (P.GG_le_HH _ _ ω).trans (P.HH_anti _ ω (Nat.sub_le _ _))) rfl
    exact ⟨r', h4.valid, (hr.E_eq t ht).trans h4.D_end.symm, (hr.G_eq t ht).trans h4.H_end.symm⟩
  r3 := by
    intro t ht u hu
    have hu' : u ∈ Set.Ico 0 r.x := ⟨hu.1, hu.2.trans ht.2⟩
    rw [hr.G_eq t ht, hr.k_eq u hu', hr.E_eq u hu', hr.E_eq t ht]
    have h1 := (mem_blocks.1 (hr.mem t ht)).2.1
    have h2 := (mem_Icc.1 (mem_blocks.1 (hr.mem u hu')).2.1).2
    exact P.GG_le_exp _ _ h1 (Nat.sub_le _ _) (by omega) (P.order hi₀ (hr.mem u hu') (hr.mem t ht) (hr.mono t ht u hu))

/-- (R4) for two rows whose last cells are compatible. -/
theorem closes {a a' : Option κ} {i i' : ℕ} (hi : i ∈ Icc 1 s.N) (hi' : i' ∈ Icc 1 s.N)
    (hτ : s.τ a (i - 1) ≤ s.τ a' i' + 1 / s.R) {f : Option κ → ℝ} {r r' : Row (Option κ)}
    {c c' : ℝ → κ × ℕ × ℕ} (hr : IsRep s b ν θ h a i f r c)
    (hr' : IsRep s b ν θ h a' i' (GG s ν θ a' i') r' c') : Row.Closes (wt s b) r r' := by
  intro t ht
  have h0 := hr.mem t ht
  obtain ⟨h1, h2, -⟩ := mem_blocks.1 h0
  rw [hr'.H_end, hr.k_eq t ht, hr'.D_end, hr.E_eq t ht, ip_comm]
  refine P.GG_le_exp _ _ hi' le_rfl (by have := (mem_Icc.1 h2).2; omega) ?_
  have h3 := P.τ_block h0 (mem_Icc.1 h1).2 hi
  have h4 : 5 / s.R = 1 / s.R + 3 / s.R + 1 / s.R := by ring
  have h5 : 0 ≤ 1 / s.R := by have := P.ok.R_pos; positivity
  linarith

omit [DecidableEq κ] in
theorem le_mean_GG (a : Option κ) (i : ℕ) : ζ ^ 2 ≤ mean (wt s b) (GG s ν θ a i) := by
  rw [mean, Fintype.sum_option, P.hζ]
  have h1 : wt s b none * GG s ν θ a i none = 1 - 2 / b := mul_one _
  rw [h1]
  exact le_add_of_nonneg_right (sum_nonneg fun K _ => mul_nonneg (P.wt_pos _).le (GG_nonneg _ _ _))

omit [DecidableEq κ] in
theorem compare' {a a' : Option κ} (ha : s.ehat a ≤ ν ^ 2) (ha' : s.ehat a' ≤ ν ^ 2) {i j : ℕ}
    (hi : i ∈ Icc 1 s.N) (hj : j ∈ Icc 1 s.N) :
    ∑ Z, s.m Z * (s.Dle a Z i * s.H a' Z j) - ε ≤ ip (wt s b) (DD s b ν a i) (GG s ν θ a' j) :=
  (P.compare ha ha' hi hj).trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (P.DD_mono a ω (Nat.sub_le _ _)) (GG_nonneg _ _ _)) (P.wt_pos ω).le)

omit [DecidableEq κ] in
theorem hb_lam {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y - ε ≤ x) (hx1 : x ≤ 1 - ζ) : hb y ≤ h x + ε := by
  have h1 := P.hblip y x (hx.trans hxy) hx
  rw [abs_of_nonneg (by linarith : 0 ≤ y - x)] at h1
  rw [← P.hbh x hx hx1]
  linarith [le_abs_self (hb y - hb x)]

/-- The row theorem for the rows of two good vertices with compatible cells. -/
theorem main {δ : ℝ} (hrow : RowAt h ζ δ) {a : Option κ} {J : κ} (ha : s.ehat a ≤ ν ^ 2)
    (hJ : s.ehat (some J) ≤ ν ^ 2) {i i' : ℕ} (hi : i ∈ Icc 1 s.N) (hi' : i' ∈ Icc 1 s.N)
    (hc : s.Compat a J i i') :
    s.S a J i i' + max (hb (s.lam a i)) (hb (s.lam (some J) i')) ≤ 1 - δ + 3 * ε := by
  have : Nonempty κ := ⟨J⟩
  obtain ⟨r, c, h1, h2, h3, h4⟩ := P.exists_rep (mem_Icc.1 hi).2 ha (GG_nonneg a i) (P.GG_le_HH a i) rfl
  obtain ⟨r', c', h1', h2', h3', h4'⟩ :=
    P.exists_rep (mem_Icc.1 hi').2 hJ (GG_nonneg (some J) i') (P.GG_le_HH (some J) i') rfl
  have key := hrow (Option κ) (wt s b) P.wt_pos P.sum_wt r r' (P.isRow (mem_Icc.1 hi).2 h1)
    (P.isRow (mem_Icc.1 hi').2 h1') (P.closes hi hi' hc.1 h1 h1') (P.closes hi' hi hc.2 h1' h1)
    (by rw [h1.H_end]; exact P.le_mean_GG a i) (by rw [h1'.H_end]; exact P.le_mean_GG _ i')
  rw [Row.S, h1.D_end, h1.H_end, h1'.D_end, h1'.H_end] at key
  have h5 := P.compare' ha hJ hi hi'
  have h6 := P.compare' hJ ha hi' hi
  have h7 : s.S a J i i' = ∑ Z, s.m Z * (s.Dle a Z i * s.H (some J) Z i') +
      ∑ Z, s.m Z * (s.Dle (some J) Z i' * s.H a Z i) := by
    simp only [Sys.S, mul_add, sum_add_distrib]
  have h8 := P.hb_lam h1.valid.x_nonneg h3 (h4 (mem_Icc.1 hi).1) h2
  have h9 := P.hb_lam h1'.valid.x_nonneg h3' (h4' (mem_Icc.1 hi').1) h2'
  have h10 : max (hb (s.lam a i)) (hb (s.lam (some J) i')) ≤ max (h r.x) (h r'.x) + ε :=
    max_le (by linarith [le_max_left (h r.x) (h r'.x)]) (by linarith [le_max_right (h r.x) (h r'.x)])
  linarith

end Hyp

end TriangleGame.Rep
