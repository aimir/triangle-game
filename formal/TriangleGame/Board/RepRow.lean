module

public import TriangleGame.Board.RepDef
public import TriangleGame.Board.RepSteps

/-!
# From approximate rows to rows: the row of a good vertex

For a good row `a` of the table, a last cell `i₀` and a last state `f` this file builds the row with the blocks
`(K; i, j)`, `i ≤ i₀`, and proves (R1) and (R2) for it.
-/

@[expose] public section

open Finset MeasureTheory TriangleGame.Steps

namespace TriangleGame.Rep

variable {κ : Type} [Fintype κ] (s : Sys κ) (b ν θ : ℝ)

open Classical in
/-- The blocks of the row `a` up to the cell `i₀`, as triples `(K, i, j)`. -/
noncomputable def blocks (a : Option κ) (i₀ : ℕ) : Finset (κ × ℕ × ℕ) :=
  {x ∈ univ ×ˢ Icc 1 i₀ ×ˢ Icc 1 s.N | ¬ Bad s ν a x.1 ∧ 0 < s.D a x.1 x.2.1 x.2.2}

/-- The length of a block. -/
def len {κ : Type} (s : Sys κ) (a : Option κ) (x : κ × ℕ × ℕ) : ℝ := s.m x.1 * s.D a x.1 x.2.1 x.2.2

/-- The blocks in the order of their cells `i`. -/
structure IsEnum (a : Option κ) (i₀ n : ℕ) (c : ℕ → κ × ℕ × ℕ) : Prop where
  mem : ∀ i < n, c i ∈ blocks s ν a i₀
  mono : ∀ i j, i ≤ j → j < n → (c i).2.1 ≤ (c j).2.1
  sum : ∀ F : κ × ℕ × ℕ → ℝ, ∑ i ∈ range n, F (c i) = ∑ x ∈ blocks s ν a i₀, F x

section row

variable (n : ℕ) (c : ℕ → κ × ℕ × ℕ) (a : Option κ) (f : Option κ → ℝ)

/-- The number of the block at a level. -/
noncomputable def ix (t : ℝ) : ℕ := idx (fun i => len s a (c i)) n t

/-- The row with the blocks `c 0, …, c (n - 1)` and the last state `f`. -/
noncomputable def mkRow : Row (Option κ) where
  x := start (fun i => len s a (c i)) n
  k t := (fun i => if i < n then some (c i).1 else none) (ix s n c a t)
  E t := (fun i => if i < n then DD s b ν (some (c i).1) ((c i).2.2 - 1) else fun _ => 0) (ix s n c a t)
  G t := (fun i => if i < n then GG s ν θ (some (c i).1) (c i).2.2 else fun _ => 0) (ix s n c a t)
  H t := (fun i => if i < n then HH s ν θ a (c i).2.1 else f) (ix s n c a t)

/-- The cell at a level. -/
noncomputable def cl (i₀ : ℕ) (t : ℝ) : ℕ := cell (fun x => x.2.1) c (fun i => len s a (c i)) n i₀ t

end row

variable {s b ν θ}

theorem mem_blocks {a : Option κ} {i₀ : ℕ} {x : κ × ℕ × ℕ} : x ∈ blocks s ν a i₀ ↔
    x.2.1 ∈ Icc 1 i₀ ∧ x.2.2 ∈ Icc 1 s.N ∧ ¬ Bad s ν a x.1 ∧ 0 < s.D a x.1 x.2.1 x.2.2 := by
  simp only [blocks, mem_filter, mem_product, mem_univ, true_and, and_assoc]

theorem exists_isEnum [Nonempty κ] (a : Option κ) (i₀ : ℕ) : ∃ n c, IsEnum s ν a i₀ n c := by
  obtain ⟨n, c, h1, h2, h3⟩ := exists_enum (blocks s ν a i₀) fun x : κ × ℕ × ℕ => x.2.1
  exact ⟨n, c, ⟨h1, h2, h3⟩⟩

namespace Hyp

variable {h hb : ℝ → ℝ} {β C₀ η ζ q ε : ℝ} (P : Hyp s b ν θ h hb β C₀ η ζ q ε)
  {a : Option κ} {i₀ n : ℕ} {c : ℕ → κ × ℕ × ℕ} {f : Option κ → ℝ}

include P

theorem len_nonneg (a : Option κ) (x : κ × ℕ × ℕ) : 0 ≤ len s a x :=
  mul_nonneg (P.ok.m_pos _).le (P.ok.D_nonneg _ _ _ _)

open Classical in
/-- Sums over the blocks up to the cell `m` as sums over the table. -/
theorem sum_blocks (a : Option κ) {i₀ m : ℕ} (hm : m ≤ i₀) (F : κ × ℕ × ℕ → ℝ) :
    ∑ x ∈ blocks s ν a i₀ with x.2.1 ≤ m, F x * len s a x =
      ∑ K, ∑ i ∈ Icc 1 m, ∑ j ∈ Icc 1 s.N,
        if Bad s ν a K then 0 else F (K, i, j) * (s.m K * s.D a K i j) := by
  have h1 : {x ∈ blocks s ν a i₀ | x.2.1 ≤ m} =
      {x ∈ (univ : Finset κ) ×ˢ Icc 1 m ×ˢ Icc 1 s.N | ¬ Bad s ν a x.1 ∧ 0 < s.D a x.1 x.2.1 x.2.2} := by
    ext x
    simp only [mem_filter, mem_blocks, mem_product, mem_univ, true_and, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨⟨⟨h1.1, h4⟩, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1.1, h1.2.trans hm⟩, h2, h3⟩, h1.2⟩
  rw [h1, sum_filter, sum_product]
  refine sum_congr rfl fun K _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [len]
  by_cases hB : Bad s ν a K
  · simp [hB]
  · rcases (P.ok.D_nonneg a K i j).lt_or_eq with h2 | h2
    · simp [hB, h2]
    · simp [← h2]

section enum

variable (e : IsEnum s ν a i₀ n c)

include e

omit P in
theorem cl_le {t : ℝ} : cl s n c a i₀ t ≤ i₀ := by
  unfold cl cell
  split_ifs with h1
  · exact (mem_Icc.1 (mem_blocks.1 (e.mem _ h1)).1).2
  · exact le_rfl

omit [Fintype κ] P e in
theorem cl_eq {t : ℝ} (ht : ix s n c a t < n) : cl s n c a i₀ t = (c (ix s n c a t)).2.1 := ite_eq_left ht

open Classical in
theorem sum_part_le' {F : κ × ℕ × ℕ → ℝ} (h0 : ∀ x, 0 ≤ F x) (t : ℝ) :
    ∑ i ∈ range n, F (c i) * part (fun i => len s a (c i)) i t ≤
      ∑ K, ∑ i ∈ Icc 1 (cl s n c a i₀ t), ∑ j ∈ Icc 1 s.N,
        if Bad s ν a K then 0 else F (K, i, j) * (s.m K * s.D a K i j) := by
  rw [← P.sum_blocks a (cl_le e)]
  exact sum_part_le (g := fun x => x.2.1) (P.len_nonneg a) e.mono e.sum
    (fun i hi => (mem_Icc.1 (mem_blocks.1 (e.mem i hi)).1).2) h0 t

open Classical in
theorem le_sum_part' {F : κ × ℕ × ℕ → ℝ} (h0 : ∀ x, 0 ≤ F x) (t : ℝ) :
    ∑ K, ∑ i ∈ Icc 1 (cl s n c a i₀ t - 1), ∑ j ∈ Icc 1 s.N,
        (if Bad s ν a K then 0 else F (K, i, j) * (s.m K * s.D a K i j)) ≤
      ∑ i ∈ range n, F (c i) * part (fun i => len s a (c i)) i t := by
  rw [← P.sum_blocks a ((Nat.sub_le _ _).trans (cl_le e))]
  refine le_trans (le_of_eq ?_) (le_sum_part (g := fun x => x.2.1) (P.len_nonneg a) e.mono e.sum (i₀ := i₀) h0 t)
  congr 1
  ext x
  simp only [mem_filter, and_congr_right_iff]
  intro hx
  have := (mem_Icc.1 (mem_blocks.1 hx).1).1
  change x.2.1 ≤ cl s n c a i₀ t - 1 ↔ x.2.1 < cl s n c a i₀ t
  omega

open Classical in
theorem sum_part_end' (F : κ × ℕ × ℕ → ℝ) :
    ∑ i ∈ range n, F (c i) * part (fun i => len s a (c i)) i (start (fun i => len s a (c i)) n) =
    ∑ K, ∑ i ∈ Icc 1 i₀, ∑ j ∈ Icc 1 s.N,
        if Bad s ν a K then 0 else F (K, i, j) * (s.m K * s.D a K i j) := by
  rw [← P.sum_blocks a le_rfl, sum_part_end (P.len_nonneg a) e.sum]
  congr 1
  ext x
  simp only [mem_filter, iff_self_and]
  exact fun hx => (mem_Icc.1 (mem_blocks.1 hx).1).2

end enum

omit P in
open Classical in
/-- The sum for the number of plays with the partner `Z`. -/
theorem sum_partner [DecidableEq κ] (Z : κ) (m : ℕ) :
    (∑ K, ∑ i ∈ Icc 1 m, ∑ j ∈ Icc 1 s.N,
        if Bad s ν a K then 0 else (if K = Z then (1 : ℝ) else 0) * (s.m K * s.D a K i j)) =
      if Bad s ν a Z then 0 else s.m Z * s.Dle a Z m := by
  rw [sum_eq_single Z]
  · by_cases hB : Bad s ν a Z
    · simp [hB]
    · simp only [hB, ite_false, ite_true, one_mul, Sys.Dle, mul_sum]
  · intro K _ hK; simp [hK]
  · intro hK; exact absurd (mem_univ _) hK

variable [DecidableEq κ]

theorem D_eq {t : ℝ} (ht : t ∈ Set.Icc 0 (mkRow s b ν θ n c a f).x) (ω : Option κ) :
    (mkRow s b ν θ n c a f).D (wt s b) t ω =
      (∑ i ∈ range n, (if some (c i).1 = ω then 1 else 0) * part (fun i => len s a (c i)) i t) / wt s b ω := by
  unfold Row.D
  congr 1
  have := integral_idx (ℓ := fun i => len s a (c i)) (n := n) (fun i => P.len_nonneg a (c i))
    (fun i => if (if i < n then some (c i).1 else none) = ω then (1 : ℝ) else 0) ht.1 ht.2
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · refine sum_congr rfl fun i hi => ?_
    simp only [mem_range.1 hi, ite_true]

theorem D_none {t : ℝ} (ht : t ∈ Set.Icc 0 (mkRow s b ν θ n c a f).x) :
    (mkRow s b ν θ n c a f).D (wt s b) t none = 0 := by
  rw [P.D_eq ht]; simp

omit [DecidableEq κ] in
theorem div_wt (Z : κ) (i : ℕ) [Decidable (Bad s ν a Z)] :
    (if Bad s ν a Z then 0 else s.m Z * s.Dle a Z i) / wt s b (some Z) = DD s b ν a i (some Z) := by
  have b0 := P.b_pos
  have hm := P.ok.m_pos Z
  simp only [wt, DD]
  split_ifs
  · simp
  · field_simp

section enum

variable (e : IsEnum s ν a i₀ n c)

include e

/-- At the level `t` all plays in the cells before the present one are made, and only plays up to this cell. -/
theorem D_le {t : ℝ} (ht : t ∈ Set.Icc 0 (mkRow s b ν θ n c a f).x) :
    ∀ ω, (mkRow s b ν θ n c a f).D (wt s b) t ω ≤ DD s b ν a (cl s n c a i₀ t) ω
  | none => (P.D_none ht).le
  | some Z => by
    classical
    rw [P.D_eq ht, ← P.div_wt]
    refine div_le_div_of_nonneg_right ?_ (P.wt_pos _).le
    have := P.sum_part_le' e (F := fun x => if x.1 = Z then 1 else 0) (fun x => by positivity) t
    dsimp only at this
    rw [sum_partner] at this
    simpa only [Option.some.injEq] using this

theorem le_D {t : ℝ} (ht : t ∈ Set.Icc 0 (mkRow s b ν θ n c a f).x) :
    ∀ ω, DD s b ν a (cl s n c a i₀ t - 1) ω ≤ (mkRow s b ν θ n c a f).D (wt s b) t ω
  | none => (P.D_none ht).ge
  | some Z => by
    classical
    rw [P.D_eq ht, ← P.div_wt]
    refine div_le_div_of_nonneg_right ?_ (P.wt_pos _).le
    have := P.le_sum_part' e (F := fun x => if x.1 = Z then 1 else 0) (fun x => by positivity) t
    dsimp only at this
    rw [sum_partner] at this
    simpa only [Option.some.injEq] using this

omit [DecidableEq κ] e in
theorem x_nonneg : 0 ≤ (mkRow s b ν θ n c a f).x := start_nonneg (fun i => P.len_nonneg a (c i)) n

theorem D_end : (mkRow s b ν θ n c a f).D (wt s b) (mkRow s b ν θ n c a f).x = DD s b ν a i₀ := by
  classical
  have ht : (mkRow s b ν θ n c a f).x ∈ Set.Icc 0 (mkRow s b ν θ n c a f).x := ⟨P.x_nonneg, le_rfl⟩
  funext ω
  rcases ω with _ | Z
  · exact P.D_none ht
  · rw [P.D_eq ht, ← P.div_wt]
    congr 1
    have := P.sum_part_end' e (F := fun x => if x.1 = Z then 1 else 0)
    dsimp only at this
    rw [sum_partner] at this
    simp only [Option.some.injEq]
    exact this

omit [DecidableEq κ] e in
theorem H_end : (mkRow s b ν θ n c a f).H (mkRow s b ν θ n c a f).x = f := by
  have : ix s n c a (mkRow s b ν θ n c a f).x = n := idx_end (fun i => P.len_nonneg a (c i)) le_rfl
  simp only [mkRow]
  rw [show ix s n c a (start (fun i => len s a (c i)) n) = n from this]
  simp

omit e in
theorem mean_D {t : ℝ} (ht : t ∈ Set.Icc 0 (mkRow s b ν θ n c a f).x) :
    mean (wt s b) ((mkRow s b ν θ n c a f).D (wt s b) t) = t := by
  have h1 : ∀ ω ∈ univ, wt s b ω * (mkRow s b ν θ n c a f).D (wt s b) t ω =
      ∑ i ∈ range n, (if some (c i).1 = ω then 1 else 0) * part (fun i => len s a (c i)) i t := by
    intro ω _
    rw [P.D_eq ht, mul_div_cancel₀ _ (P.wt_pos ω).ne']
  unfold mean
  rw [sum_congr rfl h1, sum_comm]
  simp only [← sum_mul, sum_ite_eq, mem_univ, ite_true]
  have := integral_idx (ℓ := fun i => len s a (c i)) (n := n) (fun i => P.len_nonneg a (c i))
    (fun _ => (1 : ℝ)) ht.1 ht.2
  rw [← this]; simp

/-- The level differs little from the level of the cell. -/
theorem level_le {t : ℝ} (ht : t ∈ Set.Icc 0 (mkRow s b ν θ n c a f).x) : t ≤ s.lam a (cl s n c a i₀ t) := by
  refine le_trans ?_ (P.mean_DD_le (ν := ν) a _)
  nth_rw 1 [← P.mean_D ht]
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (P.D_le e ht ω) (P.wt_pos ω).le

theorem le_level (ha : s.ehat a ≤ ν ^ 2) {t : ℝ} (ht : t ∈ Set.Icc 0 (mkRow s b ν θ n c a f).x)
    (hc : cl s n c a i₀ t ∈ Icc 1 s.N) : s.lam a (cl s n c a i₀ t) - ε ≤ t := by
  refine (P.le_mean_DD ha hc).trans ?_
  nth_rw 2 [← P.mean_D ht]
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (P.le_D e ht ω) (P.wt_pos ω).le

end enum

end Hyp

end TriangleGame.Rep
