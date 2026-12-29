module

public import TriangleGame.Board.RepRow

/-!
# From approximate rows to rows: (R2) and the bound for the level

The proof of (R2) first uses `hb` in place of `h`. It gives `x ≤ 1 - ζ`, and there `hb = h`.
-/

@[expose] public section

open Finset MeasureTheory TriangleGame.Steps

namespace TriangleGame.Rep.Hyp

variable {κ : Type} [Fintype κ] {s : Sys κ} {b ν θ : ℝ} {h hb : ℝ → ℝ} {β C₀ η ζ q ε : ℝ}
  (P : Hyp s b ν θ h hb β C₀ η ζ q ε) {a : Option κ} {i₀ n : ℕ} {c : ℕ → κ × ℕ × ℕ} {f : Option κ → ℝ}

omit [Fintype κ] in
theorem k_eq {t : ℝ} (ht : ix s n c a t < n) :
    (mkRow s b ν θ n c a f).k t = some (c (ix s n c a t)).1 := ite_eq_left ht

omit [Fintype κ] in
theorem E_eq {t : ℝ} (ht : ix s n c a t < n) : (mkRow s b ν θ n c a f).E t =
    DD s b ν (some (c (ix s n c a t)).1) ((c (ix s n c a t)).2.2 - 1) := ite_eq_left ht

omit [Fintype κ] in
theorem G_eq {t : ℝ} (ht : ix s n c a t < n) : (mkRow s b ν θ n c a f).G t =
    GG s ν θ (some (c (ix s n c a t)).1) (c (ix s n c a t)).2.2 := ite_eq_left ht

omit [Fintype κ] in
theorem H_eq {t : ℝ} (ht : ix s n c a t < n) : (mkRow s b ν θ n c a f).H t =
    HH s ν θ a (c (ix s n c a t)).2.1 := ite_eq_left ht

include P

theorem ix_lt {t : ℝ} (ht : t ∈ Set.Ico 0 (mkRow s b ν θ n c a f).x) : ix s n c a t < n :=
  idx_lt (fun i => P.len_nonneg a (c i)) ht.1 ht.2

theorem ix_end {t : ℝ} (ht : (mkRow s b ν θ n c a f).x ≤ t) : ix s n c a t = n :=
  idx_end (fun i => P.len_nonneg a (c i)) ht

omit [Fintype κ] P in
theorem good_of_not_bad {K : κ} (hK : ¬ Bad s ν a K) : s.ehat (some K) ≤ ν ^ 2 := by
  simp only [Bad, not_or, not_lt] at hK
  exact hK.1

section rho

variable [DecidableEq κ] (e : IsEnum s ν a i₀ n c) (hi₀ : i₀ ≤ s.N) (ha : s.ehat a ≤ ν ^ 2)

include e hi₀ ha

/-- (chg) and the bound for the level give the bound for the free claims at one play. -/
theorem rho_le {t : ℝ} (ht : t ∈ Set.Ico 0 (mkRow s b ν θ n c a f).x) :
    (mkRow s b ν θ n c a f).rho hb (wt s b) t ≤
      (1 + q / 2) * s.rho hb η a (c (ix s n c a t)).1 (c (ix s n c a t)).2.1 (c (ix s n c a t)).2.2 := by
  have hlt := P.ix_lt ht
  have ht' : t ∈ Set.Icc 0 (mkRow s b ν θ n c a f).x := ⟨ht.1, ht.2.le⟩
  have hcl : cl s n c a i₀ t = (c (ix s n c a t)).2.1 := cl_eq hlt
  obtain ⟨hi, hj, hB, -⟩ := mem_blocks.1 (e.mem _ hlt)
  have h1 := P.le_D (f := f) e ht'
  have h2 := P.level_le (f := f) e ht'
  have h3 := P.le_level (f := f) e ha ht'
  have hA : (mkRow s b ν θ n c a f).A (wt s b) t = ip (wt s b) ((mkRow s b ν θ n c a f).D (wt s b) t)
      (GG s ν θ (some (c (ix s n c a t)).1) (c (ix s n c a t)).2.2) := by rw [Row.A, G_eq hlt]
  have hC : (mkRow s b ν θ n c a f).C (wt s b) t =
      ip (wt s b) (DD s b ν (some (c (ix s n c a t)).1) ((c (ix s n c a t)).2.2 - 1))
        (HH s ν θ a (c (ix s n c a t)).2.1) := by rw [Row.C, E_eq hlt, H_eq hlt]
  rw [hcl] at h1 h2 h3
  revert hi hj hB h1 h2 h3 hA hC
  generalize c (ix s n c a t) = x
  obtain ⟨K, i, j⟩ := x
  intro hi hj hB h1 h2 h3 hA hC
  dsimp only at *
  have hi : i ∈ Icc 1 s.N := by rw [mem_Icc] at hi ⊢; omega
  have hK := good_of_not_bad hB
  have g1 := P.compare ha hK hi hj
  have g2 := P.compare hK ha hj hi
  have g3 : ip (wt s b) (DD s b ν a (i - 1)) (GG s ν θ (some K) j) ≤ (mkRow s b ν θ n c a f).A (wt s b) t := by
    rw [hA]
    exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (h1 ω) (GG_nonneg _ _ _)) (P.wt_pos ω).le
  have g4 : ip (wt s b) (DD s b ν (some K) (j - 1)) (GG s ν θ a i) ≤
      (mkRow s b ν θ n c a f).C (wt s b) t := by
    rw [hC]
    exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (P.GG_le_HH _ _ _) (P.DD_nonneg _ _ _)) (P.wt_pos ω).le
  have g5 : s.S a K i j = ∑ Z, s.m Z * (s.Dle a Z i * s.H (some K) Z j) +
      ∑ Z, s.m Z * (s.Dle (some K) Z j * s.H a Z i) := by
    simp only [Sys.S, mul_add, sum_add_distrib]
  have g6 : hb t ≤ hb (s.lam a i) + ε := by
    have h4 := P.hblip t (s.lam a i) ht.1 (ht.1.trans h2)
    have h5 : |t - s.lam a i| ≤ ε := by rw [abs_le]; constructor <;> linarith [h3 hi, abs_nonneg (hb t - hb (s.lam a i))]
    linarith [le_abs_self (hb t - hb (s.lam a i))]
  have hε0 : 0 ≤ ε := by linarith [h3 hi]
  have g7 : η ≤ s.rho hb η a K i j := (le_max_right _ _).trans (le_max_right _ _)
  have g8 : hb (s.lam a i) ≤ s.rho hb η a K i j := (le_max_left _ _).trans (le_max_right _ _)
  have g9 : 1 - s.S a K i j ≤ s.rho hb η a K i j := le_max_left _ _
  have g10 : 2 * ε ≤ q / 2 * s.rho hb η a K i j := by
    have := P.hε
    have := P.hq
    nlinarith
  rw [Row.rho]
  apply max_le <;> linarith

omit hi₀ ha e in
theorem rho_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (mkRow s b ν θ n c a f).rho hb (wt s b) t :=
  (P.hb0 t ht).trans (le_max_right _ _)

omit hi₀ ha e in
theorem free_none {t : ℝ} (ht : t ∈ Set.Icc 0 (mkRow s b ν θ n c a f).x) :
    (mkRow s b ν θ n c a f).free hb (wt s b) t none ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg ?_ (P.wt_pos _).le
  refine (integral_le_idx (ℓ := fun i => len s a (c i)) (n := n) (fun i => P.len_nonneg a (c i))
    (fun _ => 0) ht.1 ht.2 ?_ ?_).trans (by simp)
  · intro u hu
    split_ifs
    · linarith [P.rho_nonneg (n := n) (c := c) (a := a) (f := f) hu.1]
    · exact le_rfl
  · intro u hu
    rw [k_eq (P.ix_lt (f := f) ⟨hu.1, hu.2.trans_le ht.2⟩)]
    simp

open Classical in
theorem free_some {t : ℝ} (ht : t ∈ Set.Icc 0 (mkRow s b ν θ n c a f).x) (Z : κ) :
    (mkRow s b ν θ n c a f).free hb (wt s b) t (some Z) ≤ if Bad s ν a Z then 0 else
      (1 + q / 2) * (b * ∑ i ∈ Icc 1 (cl s n c a i₀ t), ∑ j ∈ Icc 1 s.N, s.rho hb η a Z i j * s.D a Z i j) := by
  have hq := P.hq
  have b0 := P.b_pos
  have hm := P.ok.m_pos Z
  have h1 := integral_le_idx (ℓ := fun i => len s a (c i)) (n := n) (fun i => P.len_nonneg a (c i))
    (ψ := fun u => if (mkRow s b ν θ n c a f).k u = some Z then
      2 * (mkRow s b ν θ n c a f).rho hb (wt s b) u else 0)
    (fun i => if (c i).1 = Z then 2 * ((1 + q / 2) * s.rho hb η a (c i).1 (c i).2.1 (c i).2.2) else 0)
    ht.1 ht.2 ?_ ?_
  · have h2 := h1.trans (P.sum_part_le' e (F := fun x => if x.1 = Z then
      2 * ((1 + q / 2) * s.rho hb η a x.1 x.2.1 x.2.2) else 0) (fun x => ?_) t)
    · dsimp only at h2
      rw [sum_eq_single Z] at h2
      · unfold Row.free
        rw [div_le_iff₀ (P.wt_pos _)]
        refine h2.trans (le_of_eq ?_)
        by_cases hB : Bad s ν a Z
        · simp [hB]
        · simp only [hB, ite_false, ite_true, wt, mul_sum, sum_mul]
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          field_simp
      · intro K _ hK; simp [hK]
      · intro hK; exact absurd (mem_univ _) hK
    · split_ifs
      · have := P.rho_pos a x.1 x.2.1 x.2.2
        positivity
      · exact le_rfl
  · intro u hu
    split_ifs
    · linarith [P.rho_nonneg (n := n) (c := c) (a := a) (f := f) hu.1]
    · exact le_rfl
  · intro u hu
    have hu' : u ∈ Set.Ico 0 (mkRow s b ν θ n c a f).x := ⟨hu.1, hu.2.trans_le ht.2⟩
    rw [k_eq (P.ix_lt hu')]
    simp only [Option.some.injEq]
    change _ ≤ if (c (ix s n c a u)).1 = Z then _ else _
    split_ifs
    · exact mul_le_mul_of_nonneg_left (P.rho_le (f := f) e hi₀ ha hu') zero_le_two
    · exact le_rfl

omit hi₀ ha e [DecidableEq κ] in
theorem hits_eq {t : ℝ} (ht : t ∈ Set.Icc 0 (mkRow s b ν θ n c a f).x) (ω : Option κ) :
    (mkRow s b ν θ n c a f).hits t ω =
      ∑ i ∈ range n, (2 * DD s b ν (some (c i).1) ((c i).2.2 - 1) ω * HH s ν θ a (c i).2.1 ω) *
        part (fun i => len s a (c i)) i t := by
  have := integral_idx (ℓ := fun i => len s a (c i)) (n := n) (fun i => P.len_nonneg a (c i))
    (fun i => 2 * (if i < n then DD s b ν (some (c i).1) ((c i).2.2 - 1) else fun _ => 0) ω *
      (if i < n then HH s ν θ a (c i).2.1 else f) ω) ht.1 ht.2
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · refine sum_congr rfl fun i hi => ?_
    simp only [mem_range.1 hi, ite_true]

omit hi₀ ha [DecidableEq κ] in
open Classical in
theorem hits_some {t : ℝ} (ht : t ∈ Set.Icc 0 (mkRow s b ν θ n c a f).x) (Z : κ) :
    (mkRow s b ν θ n c a f).hits t (some Z) ≤
      b * ∑ i ∈ Icc 1 (cl s n c a i₀ t), HH s ν θ a i (some Z) * s.U a Z i := by
  have b0 := P.b_pos
  rw [P.hits_eq ht]
  refine (P.sum_part_le' e (F := fun x => 2 * DD s b ν (some x.1) (x.2.2 - 1) (some Z) *
    HH s ν θ a x.2.1 (some Z)) (fun x => ?_) t).trans ?_
  · have h1 := P.DD_nonneg (some x.1) (x.2.2 - 1) (some Z)
    have h2 := HH_nonneg (s := s) (ν := ν) (θ := θ) a x.2.1 (some Z)
    positivity
  · rw [sum_comm, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [Sys.U, mul_sum, mul_sum]
    refine sum_le_sum fun L _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have h1 := P.DD_nonneg (some L) (j - 1) (some Z)
    have h2 := HH_nonneg (s := s) (ν := ν) (θ := θ) a i (some Z)
    have h3 := (P.ok.m_pos L).le
    have h4 := P.ok.D_nonneg a L i j
    have h5 := P.Dle_nonneg (some L) Z (j - 1)
    have h6 : DD s b ν (some L) (j - 1) (some Z) ≤ b / 2 * s.Dle (some L) Z (j - 1) := by
      simp only [DD]
      split_ifs
      · positivity
      · exact le_rfl
    split_ifs
    · positivity
    · calc _ ≤ 2 * (b / 2 * s.Dle (some L) Z (j - 1)) * HH s ν θ a i (some Z) * (s.m L * s.D a L i j) := by
            gcongr
        _ = _ := by ring

omit [Fintype κ] P e hi₀ ha [DecidableEq κ] in
theorem H_le_HH (hf : ∀ ω, f ω ≤ HH s ν θ a i₀ ω) (t : ℝ) (ω : Option κ) :
    (mkRow s b ν θ n c a f).H t ω ≤ HH s ν θ a (cl s n c a i₀ t) ω := by
  by_cases ht : ix s n c a t < n
  · rw [H_eq ht, cl_eq ht]
  · have h1 : (mkRow s b ν θ n c a f).H t = f := ite_eq_right ht
    have h2 : cl s n c a i₀ t = i₀ := ite_eq_right ht
    rw [h1, h2]
    exact hf ω

/-- (R2) with `hb` in place of `h`. This is (r2) in the proof of `p:rep`. -/
theorem r2_hb (hf : ∀ ω, f ω ≤ HH s ν θ a i₀ ω) {t : ℝ} (ht : t ∈ Set.Icc 0 (mkRow s b ν θ n c a f).x)
    (ω : Option κ) : (mkRow s b ν θ n c a f).H t ω ≤
      1 - (mkRow s b ν θ n c a f).free hb (wt s b) t ω - (mkRow s b ν θ n c a f).hits t ω := by
  classical
  have h1 := H_le_HH (b := b) (n := n) (c := c) hf t ω
  rcases ω with _ | Z
  · have h2 := P.free_none ht
    have h3 : (mkRow s b ν θ n c a f).hits t none = 0 := by
      rw [P.hits_eq ht]
      simp [DD]
    have h4 : HH s ν θ a (cl s n c a i₀ t) none = 1 := rfl
    linarith
  · have h2 := P.free_some e hi₀ ha ht Z
    have h3 := P.hits_some (f := f) e ht Z
    by_cases hB : Bad s ν a Z
    · have h4 : ∀ i, HH s ν θ a i (some Z) = 0 := fun i => by simp only [HH, hB, ite_true]
      simp only [h4, zero_mul, sum_const_zero, mul_zero] at h1 h3
      simp only [hB, ite_true] at h2
      linarith
    · simp only [hB, ite_false] at h2
      have := P.r2_cells hB ((cl_le (n := n) e (t := t)).trans hi₀)
      linarith

end rho

end TriangleGame.Rep.Hyp
