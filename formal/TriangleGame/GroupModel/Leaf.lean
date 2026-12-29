module

public import TriangleGame.GroupModel.Sound5

/-!
# One square of the certificate

`leafOk a b w L` checks all the numbers `L` for the square `[a, a + w) × [b, b + w]` (in units of
`1/512`) of the levels `(x_i, x_j)`. If the check succeeds, no pair of vertices with levels in this
square violates the bound of the theorem (`leaf_sound`).
-/

@[expose] public section

namespace TriangleGame.GroupModel

open Set Filter Topology

/-- The bound of the theorem holds strictly for all pairs with levels in the square
`[a, a + w) × [b, b + w]` (in units of `1/512`), as long as (H) holds. -/
def Sq (a b w : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : ι → ℝ) (T : ℝ) (plan : ℝ → ι × ι)
    (D H : ℝ → ι → ι → ℝ), Core m T plan D H → Hyp m T D H → ∀ i j : ι,
    (a : ℝ) / 512 ≤ level m (D T) i → level m (D T) i < ((a + w : ℕ) : ℝ) / 512 →
    (b : ℝ) / 512 ≤ level m (D T) j → level m (D T) j ≤ ((b + w : ℕ) : ℝ) / 512 →
    level m (D T) j ≤ level m (D T) i →
    1 / 256 < edge (level m (D T) i) (level m (D T) j) →
    S m (D T) (H T) i j < 1 - eta (edge (level m (D T) i) (level m (D T) j))

namespace Chk

/-- The unit of the checker. -/
local notation "U" => (1000000000000 : ℝ)

/-- The test at one end `x` of an interval. -/
def endOk (e s V p k z x : ℤ) : Bool :=
  decide (10000 * (2 * e * x * 1000000000000 + bif decide (s < 0) then s * (2 * z * x - z * z)
    else s * x * x) + 2 * 1000000000000 ^ 2 * (p + k * x) ≤ 20000 * 1000000000000 ^ 2 * V)

/-- `e x + s x² / 2 + (p + k x) / 10⁴ ≤ V` on the intersection of `[lo, hi]` and `[u, v]`. If `s < 0`,
the parabola is replaced by its tangent at `z`. -/
def quadOk (e s V lo hi : ℤ) (u v p k : ℤ) : Bool :=
  bif decide (min hi v < max lo u) then true else
    (fun z ↦ endOk e s V p k z (max lo u) && endOk e s V p k z (min hi v))
      (max (max lo u) (min (min hi v) (-(e * 10000 + k * 1000000000000) * 100000000 / s)))

/-- `e x + s x² / 2 + η x ≤ V` on `[lo, hi]`. -/
def etaOk (e s V lo hi : ℤ) : Bool :=
  quadOk e s V lo hi 0 10000000000 0 3600 &&
  quadOk e s V lo hi 10000000000 50000000000 (-13750000000000) 4975 &&
  quadOk e s V lo hi 50000000000 100000000000 (-30000000000000) 5300 &&
  quadOk e s V lo hi 100000000000 150000000000 100000000000000 4000 &&
  quadOk e s V lo hi 150000000000 200000000000 250000000000000 3000 &&
  quadOk e s V lo hi 200000000000 1000000000000 850000000000000 0

/-- `e x + s x² / 2 + η (1 - x) ≤ V` on `[lo, hi]`. -/
def etaOk' (e s V lo hi : ℤ) : Bool :=
  quadOk e s V lo hi 990000000000 1000000000000 3600000000000000 (-3600) &&
  quadOk e s V lo hi 950000000000 990000000000 4961250000000000 (-4975) &&
  quadOk e s V lo hi 900000000000 950000000000 5270000000000000 (-5300) &&
  quadOk e s V lo hi 850000000000 900000000000 4100000000000000 (-4000) &&
  quadOk e s V lo hi 800000000000 850000000000 3250000000000000 (-3000) &&
  quadOk e s V lo hi 0 800000000000 850000000000000 0

theorem affine_le {α γ u v x : ℝ} (hu : u ≤ x) (hv : x ≤ v) (h1 : α * u + γ ≤ 0)
    (h2 : α * v + γ ≤ 0) : α * x + γ ≤ 0 := by
  rcases le_total α 0 with h | h
  · have := mul_le_mul_of_nonpos_left hu h; linarith
  · have := mul_le_mul_of_nonneg_left hv h; linarith

theorem endOk_sound {e s V p k z x : ℤ} (h : endOk e s V p k z x = true) :
    (0 ≤ s → 10000 * (2 * e * x * U + s * x * x) + 2 * U ^ 2 * (p + k * x)
      ≤ (20000 * U ^ 2 * V : ℝ)) ∧
    (s < 0 → 10000 * (2 * e * x * U + s * (2 * z * x - z * z)) + 2 * U ^ 2 * (p + k * x)
      ≤ (20000 * U ^ 2 * V : ℝ)) := by
  unfold endOk at h
  have h := of_decide_eq_true h
  constructor <;> intro hs
  · rw [decide_eq_false (not_lt.2 hs), Bool.cond_false] at h
    exact_mod_cast h
  · rw [decide_eq_true hs, Bool.cond_true] at h
    exact_mod_cast h

theorem quadOk_sound {e s V lo hi u v p k : ℤ} (h : quadOk e s V lo hi u v p k = true) {x : ℝ}
    (h1 : (lo : ℝ) / U ≤ x) (h2 : x ≤ (hi : ℝ) / U) (h3 : (u : ℝ) / U ≤ x) (h4 : x ≤ (v : ℝ) / U) :
    (e : ℝ) / U * x + (s : ℝ) / U * x ^ 2 / 2 + ((p : ℝ) / U + k * x) / 10000 ≤ (V : ℝ) / U := by
  obtain ⟨X, rfl⟩ : ∃ X, x = X / U := ⟨x * U, by field_simp⟩
  have g1 := (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < U)).1 h1
  have g2 := (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < U)).1 h2
  have g3 := (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < U)).1 h3
  have g4 := (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < U)).1 h4
  have k1 : ((max lo u : ℤ) : ℝ) ≤ X := by rw [Int.cast_max]; exact max_le g1 g3
  have k2 : X ≤ ((min hi v : ℤ) : ℝ) := by rw [Int.cast_min]; exact le_min g2 g4
  unfold quadOk at h
  beta_reduce at h
  have k3 : ¬ min hi v < max lo u := by
    rw [not_lt]; exact_mod_cast k1.trans k2
  rw [decide_eq_false k3, Bool.cond_false, Bool.and_eq_true] at h
  obtain ⟨e1, e2⟩ := h
  generalize max lo u = a at *
  generalize min hi v = b at *
  generalize max a (min b (-(e * 10000 + k * 1000000000000) * 100000000 / s)) = z at *
  have key : 10000 * (2 * e * X * U + s * X * X) + 2 * U ^ 2 * (p + k * X)
      ≤ (20000 * U ^ 2 * V : ℝ) := by
    rcases le_or_gt 0 s with hs | hs
    · have e1 := (endOk_sound e1).1 hs
      have e2 := (endOk_sound e2).1 hs
      have hsR : (0 : ℝ) ≤ s := by exact_mod_cast hs
      have h5 : (s : ℝ) * X * X ≤ s * ((a + b) * X - a * b) := by
        have := mul_nonneg hsR (mul_nonneg (sub_nonneg.2 k1) (sub_nonneg.2 k2))
        linarith
      have := affine_le (α := 10000 * (2 * e * U + s * (a + b)) + 2 * U ^ 2 * k)
        (γ := -10000 * s * a * b + 2 * U ^ 2 * p - 20000 * U ^ 2 * V) k1 k2 (by linarith)
        (by linarith)
      linarith
    · have e1 := (endOk_sound e1).2 hs
      have e2 := (endOk_sound e2).2 hs
      have hsR : (s : ℝ) ≤ 0 := by exact_mod_cast hs.le
      have h5 : (s : ℝ) * X * X ≤ s * (2 * z * X - z * z) := by
        have := mul_nonpos_of_nonpos_of_nonneg hsR (sq_nonneg (X - z))
        linarith
      have := affine_le (α := 10000 * (2 * e * U + s * (2 * z)) + 2 * U ^ 2 * k)
        (γ := -10000 * s * z * z + 2 * U ^ 2 * p - 20000 * U ^ 2 * V) k1 k2 (by linarith)
        (by linarith)
      linarith
  refine le_of_mul_le_mul_right ?_ (by norm_num : (0:ℝ) < 20000 * U ^ 3)
  have e3 : ((e : ℝ) / U * (X / U) + (s : ℝ) / U * (X / U) ^ 2 / 2
      + ((p : ℝ) / U + k * (X / U)) / 10000) * (20000 * U ^ 3)
      = 10000 * (2 * e * X * U + s * X * X) + 2 * U ^ 2 * (p + k * X) := by
    field_simp; ring
  have e4 : (V : ℝ) / U * (20000 * U ^ 3) = 20000 * U ^ 2 * V := by field_simp
  rw [e3, e4]
  exact key

theorem etaOk_sound {e s V lo hi : ℤ} (h : etaOk e s V lo hi = true) {x : ℝ}
    (h1 : (lo : ℝ) / U ≤ x) (h2 : x ≤ (hi : ℝ) / U) (h3 : 0 ≤ x) (h4 : x ≤ 1) :
    (e : ℝ) / U * x + (s : ℝ) / U * x ^ 2 / 2 + eta x ≤ (V : ℝ) / U := by
  unfold etaOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := h
  rcases le_total x 0.01 with k | k
  · refine le_trans (le_of_eq ?_) (quadOk_sound c1 h1 h2 (by norm_num; linarith) (by
      norm_num at k ⊢; linarith))
    rw [eta_p1 k]; push_cast; ring
  rcases le_total x 0.05 with k' | k'
  · refine le_trans (le_of_eq ?_) (quadOk_sound c2 h1 h2 (by norm_num at k ⊢; linarith) (by
      norm_num at k' ⊢; linarith))
    rw [eta_p2 k k']; push_cast; ring
  rcases le_total x 0.1 with k | k
  · refine le_trans (le_of_eq ?_) (quadOk_sound c3 h1 h2 (by norm_num at k' ⊢; linarith) (by
      norm_num at k ⊢; linarith))
    rw [eta_p3 k' k]; push_cast; ring
  rcases le_total x 0.15 with k' | k'
  · refine le_trans (le_of_eq ?_) (quadOk_sound c4 h1 h2 (by norm_num at k ⊢; linarith) (by
      norm_num at k' ⊢; linarith))
    rw [eta_p4 k k']; push_cast; ring
  rcases le_total x 0.2 with k | k
  · refine le_trans (le_of_eq ?_) (quadOk_sound c5 h1 h2 (by norm_num at k' ⊢; linarith) (by
      norm_num at k ⊢; linarith))
    rw [eta_p5 k' k]; push_cast; ring
  · refine le_trans (le_of_eq ?_) (quadOk_sound c6 h1 h2 (by norm_num at k ⊢; linarith) (by
      norm_num; linarith))
    rw [eta_p6 k]; push_cast; ring

theorem etaOk'_sound {e s V lo hi : ℤ} (h : etaOk' e s V lo hi = true) {x : ℝ}
    (h1 : (lo : ℝ) / U ≤ x) (h2 : x ≤ (hi : ℝ) / U) (h3 : 0 ≤ x) (h4 : x ≤ 1) :
    (e : ℝ) / U * x + (s : ℝ) / U * x ^ 2 / 2 + eta (1 - x) ≤ (V : ℝ) / U := by
  unfold etaOk' at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := h
  rcases le_total (1 - x) 0.01 with k | k
  · refine le_trans (le_of_eq ?_) (quadOk_sound c1 h1 h2 (by norm_num at k ⊢; linarith) (by
      norm_num; linarith))
    rw [eta_p1 k]; push_cast; ring
  rcases le_total (1 - x) 0.05 with k' | k'
  · refine le_trans (le_of_eq ?_) (quadOk_sound c2 h1 h2 (by norm_num at k' ⊢; linarith) (by
      norm_num at k ⊢; linarith))
    rw [eta_p2 k k']; push_cast; ring
  rcases le_total (1 - x) 0.1 with k | k
  · refine le_trans (le_of_eq ?_) (quadOk_sound c3 h1 h2 (by norm_num at k ⊢; linarith) (by
      norm_num at k' ⊢; linarith))
    rw [eta_p3 k' k]; push_cast; ring
  rcases le_total (1 - x) 0.15 with k' | k'
  · refine le_trans (le_of_eq ?_) (quadOk_sound c4 h1 h2 (by norm_num at k' ⊢; linarith) (by
      norm_num at k ⊢; linarith))
    rw [eta_p4 k k']; push_cast; ring
  rcases le_total (1 - x) 0.2 with k | k
  · refine le_trans (le_of_eq ?_) (quadOk_sound c5 h1 h2 (by norm_num at k ⊢; linarith) (by
      norm_num at k' ⊢; linarith))
    rw [eta_p5 k' k]; push_cast; ring
  · refine le_trans (le_of_eq ?_) (quadOk_sound c6 h1 h2 (by norm_num; linarith) (by
      norm_num at k ⊢; linarith))
    rw [eta_p6 k]; push_cast; ring

/-- The numbers for one square. -/
structure LeafN where
  r : ℕ
  ν : ℕ
  /-- `y₀ + 20000` -/
  y : ℕ
  ra : RowN
  rb : RowN
  va : ℤ
  va' : ℤ
  vb : ℤ
  vb' : ℤ
  ts : List (List Tr)

/-- All checks for one square. -/
noncomputable def leafOk (a b w : ℕ) (L : LeafN) : Bool :=
  (nuOk L.r L.ν && (rowDataOk L.r L.ν L.ra && (rowDataOk L.r L.ν L.rb &&
    cellsOk L.ra.kw L.ra.n L.rb.kw L.rb.n L.ra.lines L.rb.lines L.y L.rb.sides L.ra.sides L.ts))) &&
  ((Nat.ble 20000000000000000 L.y && (Nat.ble ((a + w) * 1953125000) L.ra.x &&
    Nat.ble ((b + w) * 1953125000) L.rb.x)) &&
  ((quadOk (L.ra.eP - L.ra.eN) (L.ra.sP - L.ra.sN) L.va (a * 1953125000) ((a + w) * 1953125000)
      0 1000000000000 0 0 &&
    etaOk' (L.ra.eP - L.ra.eN) (L.ra.sP - L.ra.sN) L.va' (a * 1953125000) ((a + w) * 1953125000)) &&
  ((quadOk (L.rb.eP - L.rb.eN) (L.rb.sP - L.rb.sN) L.vb (b * 1953125000) ((b + w) * 1953125000)
      0 1000000000000 0 0 &&
    etaOk (L.rb.eP - L.rb.eN) (L.rb.sP - L.rb.sN) L.vb' (b * 1953125000) ((b + w) * 1953125000)) &&
  (decide (L.va + L.vb' + L.y < 20001000000000000) &&
    decide (L.va' + L.vb + L.y < 20001000000000000)))))

end Chk

open Chk in
/-- The bound for one pair. -/
theorem Core.pair_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} {T : ℝ}
    {plan : ℝ → ι × ι} {D H : ℝ → ι → ι → ℝ} (h : Core m T plan D H) (hH : Hyp m T D H) (a b : ι)
    {r ν y : ℕ} {Ra Rb : RowN} {ts : List (List Tr)} (hnu : nuOk r ν = true)
    (hRa : rowDataOk r ν Ra = true) (hRb : rowDataOk r ν Rb = true)
    (hc : cellsOk Ra.kw Ra.n Rb.kw Rb.n Ra.lines Rb.lines y Rb.sides Ra.sides ts = true)
    (hy : 20000000000000000 ≤ y) (hxa : level m (D T) a ≤ (Ra.x : ℝ) / 1000000000000)
    (hxb : level m (D T) b ≤ (Rb.x : ℝ) / 1000000000000) :
    S m (D T) (H T) a b ≤ ((y : ℝ) / 1000000000000 - 20000)
      + (Ra.mult.e * level m (D T) a + Ra.mult.s * level m (D T) a ^ 2 / 2)
      + (Rb.mult.e * level m (D T) b + Rb.mult.s * level m (D T) b ^ 2 / 2) := by
  obtain ⟨hr, hr1, hν⟩ := nuOk_sound hnu
  have hA := rowDataOk_sound hRa
  have hB := rowDataOk_sound hRb
  have hT : T ∈ Icc 0 T := ⟨h.T_nonneg, le_rfl⟩
  have hκ := kappa_le hr hr1
  have hκ0 : 0 ≤ (r : ℝ) / 1000000000000 * (65535 / 65536) := by positivity
  -- the classes
  choose ca hca ha0 ha1 using fun l ↦ hA.cover (H T b l) (h.H_nonneg hT b l) (h.H_le_one hT b l)
  choose cb hcb hb0 hb1 using fun l ↦ hB.cover (H T a l) (h.H_nonneg hT a l) (h.H_le_one hT a l)
  have hcoup : ∀ (R : RowN) (κ : ℝ), RowGood R ν κ → ∀ (b' : ι) (c : ι → Side),
      (∀ l, c l ∈ R.sides) → (∀ l, ((c l).lo : ℝ) / 1000000000000 ≤ H T b' l) →
      ∀ l, ∀ t ∈ Icc 0 T, R.mult.ga (c l) * (2 * dot m (D t l) (D T b'))
        ≤ R.mult.ga (c l) * -Real.log (H T b' l) := by
    intro R κ hR b' c hc hlo l t ht
    rcases (h.H_nonneg hT b' l).eq_or_lt with h0 | h0
    · have h1 := hlo l
      rw [← h0] at h1
      have h2 : ((c l).lo : ℝ) ≤ 0 := by
        rwa [div_le_iff₀ (by norm_num), zero_mul] at h1
      have h3 : (c l).lo = 0 := by exact_mod_cast le_antisymm h2 (Nat.cast_nonneg _)
      have h4 : R.mult.ga (c l) = 0 := by
        simp only [RowN.mult, (hR.sides _ (hc l)).zero h3]; simp
      rw [h4, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left (h.coupling b' l ht h0) ?_
      simp only [RowN.mult]; positivity
  obtain ⟨Va, Ga, hGa, hsa, hba⟩ := h.row_bound hH a (mult_ok Ra {c | c ∈ Ra.sides}) (cl := ca) hca
    hr hν hκ0 hκ hxa (hcoup Ra _ hA b ca hca ha0)
  obtain ⟨Vb, Gb, hGb, hsb, hbb⟩ := h.row_bound hH b (mult_ok Rb {c | c ∈ Rb.sides}) (cl := cb) hcb
    hr hν hκ0 hκ hxb (hcoup Rb _ hB a cb hcb hb0)
  have hcell : ∀ j, D T a j * H T b j + D T b j * H T a j + (Va j - D T b j * Ga j)
      + (Vb j - D T a j * Gb j) ≤ (y : ℝ) / 1000000000000 - 20000 := by
    intro j
    obtain ⟨t, ht⟩ := cellsOk_sound hc (hca j) (hcb j)
    refine trOk_sound hA hB (hca j) (hcb j) ht ⟨?_, by simp⟩ ⟨?_, by simp⟩ (ha0 j) (ha1 j) (hb0 j)
      (hb1 j) (hGa j) (hGb j) (hba j) (hbb j)
    · simpa using h.D_nonneg hT a j
    · simpa using h.D_nonneg hT b j
  have h1 : ∑ j, m j * (D T a j * H T b j + D T b j * H T a j + (Va j - D T b j * Ga j)
      + (Vb j - D T a j * Gb j)) ≤ (∑ j, m j) * ((y : ℝ) / 1000000000000 - 20000) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcell j) (h.m_pos j).le
  have h2 : ∑ j, m j * (D T a j * H T b j + D T b j * H T a j + (Va j - D T b j * Ga j)
      + (Vb j - D T a j * Gb j)) = S m (D T) (H T) a b + ∑ j, m j * (Va j - D T b j * Ga j)
      + ∑ j, m j * (Vb j - D T a j * Gb j) := by
    simp only [S, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h3 : 0 ≤ (y : ℝ) / 1000000000000 - 20000 := by
    rw [sub_nonneg, le_div_iff₀ (by norm_num)]
    have : (20000000000000000 : ℝ) ≤ y := by exact_mod_cast hy
    linarith
  have h4 := mul_le_mul_of_nonneg_right h.m_sum.le h3
  rw [h2] at h1
  linarith

open Chk in
theorem leaf_sound {a b w : ℕ} (L : LeafN) (hL : leafOk a b w L = true) : Sq a b w := by
  unfold leafOk at hL
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hL
  obtain ⟨⟨c1, c2, c3, c4⟩, ⟨c5, c6, c7⟩, ⟨c8, c9⟩, ⟨c10, c11⟩, c12, c13⟩ := hL
  have c6 : (a + w) * 1953125000 ≤ L.ra.x := Nat.le_of_ble_eq_true c6
  have c7 : (b + w) * 1953125000 ≤ L.rb.x := Nat.le_of_ble_eq_true c7
  intro ι _ _ m T plan D H h hH i j hi0 hi1 hj0 hj1 hji _
  have hT : T ∈ Icc 0 T := ⟨h.T_nonneg, le_rfl⟩
  have h1 := h.level_nonneg hT i
  have h2 := (h.level_lt_one i hT).le
  have h3 := h.level_nonneg hT j
  have h4 := (h.level_lt_one j hT).le
  have c6R : (((a + w : ℕ) : ℝ)) * 1953125000 ≤ L.ra.x := by exact_mod_cast c6
  have c7R : (((b + w : ℕ) : ℝ)) * 1953125000 ≤ L.rb.x := by exact_mod_cast c7
  have key := h.pair_bound hH i j c1 c2 c3 c4 (Nat.le_of_ble_eq_true c5)
    (by rw [le_div_iff₀ (by norm_num)]; linarith) (by rw [le_div_iff₀ (by norm_num)]; linarith)
  push_cast at hi1 hj1
  have a1 : (((a * 1953125000 : ℤ)) : ℝ) / 1000000000000 ≤ level m (D T) i := by
    push_cast; linarith
  have a2 : level m (D T) i ≤ ((((a + w) * 1953125000 : ℤ)) : ℝ) / 1000000000000 := by
    push_cast; linarith
  have a3 : (((b * 1953125000 : ℤ)) : ℝ) / 1000000000000 ≤ level m (D T) j := by
    push_cast; linarith
  have a4 : level m (D T) j ≤ ((((b + w) * 1953125000 : ℤ)) : ℝ) / 1000000000000 := by
    push_cast; linarith
  have b1 := quadOk_sound c8 a1 a2 (by norm_num; exact h1) (by norm_num; exact h2)
  have b2 := etaOk'_sound c9 a1 a2 h1 h2
  have b3 := quadOk_sound c10 a3 a4 (by norm_num; exact h3) (by norm_num; exact h4)
  have b4 := etaOk_sound c11 a3 a4 h3 h4
  have d1 : ((L.va + L.vb' + L.y : ℤ) : ℝ) < 20001000000000000 := by exact_mod_cast c12
  have d2 : ((L.va' + L.vb + L.y : ℤ) : ℝ) < 20001000000000000 := by exact_mod_cast c13
  simp only [RowN.mult] at key
  push_cast at b1 b2 b3 b4 d1 d2
  have e1 : edge (level m (D T) i) (level m (D T) j)
      = max (level m (D T) j) (1 - level m (D T) i) := by
    rw [edge, min_eq_right hji, max_eq_left hji]
  rw [e1]
  generalize level m (D T) i = x at *
  generalize level m (D T) j = z at *
  rcases max_cases z (1 - x) with ⟨e2, _⟩ | ⟨e2, _⟩
  · rw [e2]; linarith
  · rw [e2]; linarith

end TriangleGame.GroupModel
