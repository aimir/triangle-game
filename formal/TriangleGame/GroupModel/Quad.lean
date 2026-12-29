module

public import TriangleGame.GroupModel.Leaf

/-!
# The subdivision of the square of the levels

`Sq a b w` for a large square follows from the four parts (`Sq.split`). Some squares need no
certificate, because there the bound is easy.
-/

@[expose] public section

namespace TriangleGame.GroupModel

open Set Filter Topology

theorem edge_eq {x y : ℝ} (h : y ≤ x) : edge x y = max y (1 - x) := by
  rw [edge, min_eq_right h, max_eq_left h]

theorem Sq.split {a b w : ℕ} (h1 : Sq a b w) (h2 : Sq a (b + w) w) (h3 : Sq (a + w) b w)
    (h4 : Sq (a + w) (b + w) w) : Sq a b (w + w) := by
  intro ι _ _ m T plan D H h hH i j hi0 hi1 hj0 hj1 hji he
  rw [← add_assoc] at hi1 hj1
  rcases lt_or_ge (level m (D T) i) (((a + w : ℕ) : ℝ) / 512) with k1 | k1
  · rcases le_total (level m (D T) j) (((b + w : ℕ) : ℝ) / 512) with k2 | k2
    · exact h1 ι m T plan D H h hH i j hi0 k1 hj0 k2 hji he
    · exact h2 ι m T plan D H h hH i j hi0 k1 k2 hj1 hji he
  · rcases le_total (level m (D T) j) (((b + w : ℕ) : ℝ) / 512) with k2 | k2
    · exact h3 ι m T plan D H h hH i j k1 hi1 hj0 k2 hji he
    · exact h4 ι m T plan D H h hH i j k1 hi1 k2 hj1 hji he

/-- The second level is larger: nothing to prove. -/
theorem Sq.order {a b w : ℕ} (hab : a + w ≤ b) : Sq a b w := by
  intro ι _ _ m T plan D H h hH i j hi0 hi1 hj0 hj1 hji he
  have : ((a + w : ℕ) : ℝ) ≤ b := by exact_mod_cast hab
  linarith

/-- Near the corner `(1, 0)` nothing is claimed by `Sq`. -/
theorem Sq.axis {a b w : ℕ} (h1 : 510 ≤ a) (h2 : b + w ≤ 2) : Sq a b w := by
  intro ι _ _ m T plan D H h hH i j hi0 hi1 hj0 hj1 hji he
  have k1 : (510 : ℝ) ≤ a := by exact_mod_cast h1
  have k2 : ((b + w : ℕ) : ℝ) ≤ 2 := by exact_mod_cast h2
  rw [edge_eq hji] at he
  rcases lt_max_iff.1 he with k | k <;> linarith

/-- Here `S ≤ x_i + x_j` suffices. -/
theorem Sq.sum {a b w : ℕ} (hab : a + b + 2 * w ≤ 468) : Sq a b w := by
  intro ι _ _ m T plan D H h hH i j hi0 hi1 hj0 hj1 hji he
  have hT : T ∈ Icc 0 T := ⟨h.T_nonneg, le_rfl⟩
  have k1 : (((a + b + 2 * w : ℕ)) : ℝ) ≤ 468 := by exact_mod_cast hab
  have k2 := h.A_le hT i j
  have k3 := h.A_le hT j i
  have k4 := eta_le (edge (level m (D T) i) (level m (D T) j))
  rw [S_eq]
  push_cast at k1 hi1 hj1
  linarith

/-- Here the lemma "both" suffices, with the parameters `r` and `r'`. -/
theorem Sq.both {a b w r ν r' ν' : ℕ} (h1 : Chk.nuOk r ν = true) (h2 : Chk.nuOk r' ν' = true)
    (ha : a ≤ 512) (hb : b ≤ 512)
    (h3 : (512 - a) ^ 2 * r' * 1000000000000 ^ 2 + (512 - b) ^ 2 * r * 1000000000000 ^ 2
      + 2 * 512 ^ 2 * r * r' * (ν + ν') < 2 * 512 ^ 2 * r * r' * 915000000000) : Sq a b w := by
  intro ι _ _ m T plan D H h hH i j hi0 hi1 hj0 hj1 hji he
  have hT : T ∈ Icc 0 T := ⟨h.T_nonneg, le_rfl⟩
  obtain ⟨r0, -, n1⟩ := Chk.nuOk_sound h1
  obtain ⟨r0', -, n2⟩ := Chk.nuOk_sound h2
  have k1 := h.both hH i j r0 hT
  have k2 := h.both hH j i r0' hT
  have k3 := Nfun_mono ((r : ℝ) / 1000000000000) (h.level_lt_one j hT).le
  have k4 := Nfun_mono ((r' : ℝ) / 1000000000000) (h.level_lt_one i hT).le
  have k5 := eta_le (edge (level m (D T) i) (level m (D T) j))
  have k6 := h.level_lt_one i hT
  have k7 := h.level_lt_one j hT
  have hr : (0 : ℝ) < r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · simp at r0
    · exact_mod_cast h
  have hr' : (0 : ℝ) < r' := by
    rcases Nat.eq_zero_or_pos r' with rfl | h
    · simp at r0'
    · exact_mod_cast h
  have k8 : (1 - level m (D T) i) ^ 2 ≤ ((512 - a) / 512 : ℝ) ^ 2 := by
    apply pow_le_pow_left₀ <;> linarith
  have k9 : (1 - level m (D T) j) ^ 2 ≤ ((512 - b) / 512 : ℝ) ^ 2 := by
    apply pow_le_pow_left₀ <;> linarith
  have k8 := div_le_div_of_nonneg_right k8 (by positivity : 0 ≤ 2 * ((r : ℝ) / 1000000000000))
  have k9 := div_le_div_of_nonneg_right k9 (by positivity : 0 ≤ 2 * ((r' : ℝ) / 1000000000000))
  have h3R : ((512 - a : ℕ) : ℝ) ^ 2 * r' * 1000000000000 ^ 2
      + ((512 - b : ℕ) : ℝ) ^ 2 * r * 1000000000000 ^ 2
      + 2 * 512 ^ 2 * r * r' * (ν + ν') < 2 * 512 ^ 2 * r * r' * 915000000000 := by
    exact_mod_cast h3
  rw [Nat.cast_sub ha, Nat.cast_sub hb] at h3R
  push_cast at h3R
  have k10 : ((512 - a) / 512 : ℝ) ^ 2 / (2 * ((r : ℝ) / 1000000000000))
      + ((512 - b) / 512 : ℝ) ^ 2 / (2 * ((r' : ℝ) / 1000000000000))
      + ((ν : ℝ) / 1000000000000 + (ν' : ℝ) / 1000000000000) < 0.915 := by
    have e1 : ((512 - a) / 512 : ℝ) ^ 2 / (2 * ((r : ℝ) / 1000000000000))
      + ((512 - b) / 512 : ℝ) ^ 2 / (2 * ((r' : ℝ) / 1000000000000))
      + ((ν : ℝ) / 1000000000000 + (ν' : ℝ) / 1000000000000)
      = (((512 - a) : ℝ) ^ 2 * r' * 1000000000000 ^ 2 + (512 - b) ^ 2 * r * 1000000000000 ^ 2
      + 2 * 512 ^ 2 * r * r' * (ν + ν')) / (2 * 512 ^ 2 * r * r' * 1000000000000) := by
      field_simp
    rw [e1, div_lt_iff₀ (by positivity)]
    linarith
  rw [S_eq]
  linarith

end TriangleGame.GroupModel
