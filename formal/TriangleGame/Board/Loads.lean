module

public import TriangleGame.Board.Core
public import TriangleGame.Board.LoadsBack
public import TriangleGame.Board.LoadsSix

/-!
# Lemma 11 of the text: loads
-/

@[expose] public section

open Finset

namespace TriangleGame

/-- There is always a choice of the vertices that are served. -/
theorem exists_serveOk {n : ℕ} (a : Fin n → ℕ) (l : ℕ) {Γ : ℝ} (hΓ : 0 ≤ Γ) : ∃ B, ServeOk n a l Γ B := by
  classical
  let p : Finset (Fin n) → Prop := fun B =>
    (∀ x ∈ B, l ≤ a x) ∧ (∑ x ∈ B, (a x : ℝ)) ≤ Γ ∧ ∀ x ∈ B, ∀ y ∉ B, a y ≤ a x
  -- take a largest set that satisfies the first three conditions
  obtain ⟨B, hB, hmax⟩ := exists_max_image (univ.filter p) card ⟨∅, by simp [p, hΓ]⟩
  obtain ⟨h1, h2, h3⟩ : p B := (mem_filter.1 hB).2
  refine ⟨B, h1, h2, h3, fun y hy hly => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨z, hz, hzm⟩ := exists_max_image (univ \ B) a ⟨y, by simp [hy]⟩
  have hzB : z ∉ B := by simpa using hz
  have hp : p (insert z B) := by
    refine ⟨fun x hx => ?_, ?_, fun x hx y' hy' => ?_⟩
    · rcases mem_insert.1 hx with rfl | hx
      · exact hly.trans (hzm y (by simp [hy]))
      · exact h1 x hx
    · rw [sum_insert hzB]
      linarith [hcon z hzB]
    · rw [mem_insert, not_or] at hy'
      rcases mem_insert.1 hx with rfl | hx
      · exact hzm y' (by simp [hy'.2])
      · exact h3 x hx y' hy'.2
  have := hmax _ (mem_filter.2 ⟨mem_univ _, hp⟩)
  rw [card_insert_of_notMem hzB] at this
  omega

variable {n : ℕ} {K : Cst} {P : Course (Pr n)} {T t : ℕ}

theorem loads_serveOk (K : Cst) (P : Course (Pr n)) (t : ℕ) :
    ServeOk n (fun x => (loadMidAt K P t x).card) (elln n) (K.Γ n) (served K P t) := by
  have h := exists_serveOk (fun x => (loadMidAt K P t x).card) (elln n) (loads_Γ_nonneg K n)
  unfold served serve
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The loads at the end of turn `t - 1` without the pairs closed in step (6) of this turn: `P_{t-1}(x)` of the text. -/
noncomputable def loadsEnd (K : Cst) (P : Course (Pr n)) : ℕ → Fin n → Finset (Fin n)
  | 0, _ => ∅
  | t + 1, x => if x ∈ served K P t then ∅ else loadMidAt K P t x

/-- The pairs closed in step (6) of turn `t - 1`. -/
def loadsPrev (P : Course (Pr n)) : ℕ → Finset (Pr n)
  | 0 => ∅
  | t + 1 => (P t).cl \ (P t).pre

theorem loads_load_eq (K : Cst) (P : Course (Pr n)) (t : ℕ) (x : Fin n) :
    load K P t x = loadsEnd K P t x ∪ Nb (loadsPrev P t) x := by
  cases t with
  | zero => ext y; simp [load, loadsEnd, loadsPrev, Nb]
  | succ t => rfl

theorem loads_mid_eq (K : Cst) (P : Course (Pr n)) (t : ℕ) (x : Fin n) :
    loadMidAt K P t x = load K P t x ∪ Nb (insert (P t).m (P t).pre) x := rfl

theorem loads_prev_sub (h : TurnOk K P t) : loadsPrev P (t + 1) ⊆ six K P t := by
  intro e he
  simp only [loadsPrev, h.cl_eq, mem_sdiff, mem_union] at he
  tauto

theorem loads_card_pre {pre : Finset (Pr n)} {m : Pr n} (hb : LoadsBig K n)
    (h : (pre.card : ℝ) ≤ (1 + K.ρ / 2) * K.q n) : ((insert m pre).card : ℝ) ≤ 2 * K.q n := by
  have h1 : ((insert m pre).card : ℝ) ≤ pre.card + 1 := by exact_mod_cast card_insert_le m pre
  have h2 : (2 : ℝ) ≤ K.q n := by
    have hl := hb.log_ge
    have h3 : (1 : ℝ) ≤ Real.log n ^ 6 := one_le_pow₀ (by linarith)
    have h4 : (2 : ℝ) ≤ Real.log n ^ 6 := by
      have : Real.log n ^ 1 ≤ Real.log n ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    nlinarith [hb.ell_ge, hb.q_ge]
  nlinarith [K.ρ_lt]

/-- What is proved by induction on the time: all loads are at most `2 ℓ` without the pairs of the last step (6), and
this step was cheap. -/
structure LoadsInv (K : Cst) (P : Course (Pr n)) (t : ℕ) : Prop where
  le : ∀ x, (loadsEnd K P t x).card ≤ 2 * elln n
  prev : ((loadsPrev P t).card : ℝ) ≤ K.ρ * K.q n / 8
  prev_deg : ∀ x, ((Nb (loadsPrev P t) x).card : ℝ) ≤ K.q n / Real.log n ^ 2

/-- The load at the start of a turn. -/
theorem LoadsInv.load_le (hb : LoadsBig K n) (h : LoadsInv K P t) (x : Fin n) :
    ((load K P t x).card : ℝ) ≤ 2 * K.q n / Real.log n ^ 2 ∧
      2 * (elln n : ℝ) ≤ K.q n / Real.log n ^ 2 := by
  have hl := hb.log_ge
  have hell : (0 : ℝ) < elln n := lt_of_lt_of_le (by positivity) hb.ell_ge
  have h1 : ((load K P t x).card : ℝ) ≤ (loadsEnd K P t x).card + (Nb (loadsPrev P t) x).card := by
    rw [loads_load_eq]
    exact_mod_cast card_union_le _ _
  have h2 : ((loadsEnd K P t x).card : ℝ) ≤ 2 * elln n := by exact_mod_cast h.le x
  have h3 := h.prev_deg x
  have h4 : 2 * (elln n : ℝ) ≤ K.q n / Real.log n ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ hb.q_ge
    have h5 : 2 * Real.log n ^ 2 ≤ Real.log n ^ 6 := by
      have h6 : Real.log n ^ 3 ≤ Real.log n ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith [sq_nonneg (Real.log n)]
    nlinarith
  refine ⟨?_, h4⟩
  rw [mul_div_assoc]
  linarith

/-- The cost of step (6), from the invariant at the start of the turn. -/
theorem LoadsInv.six (hb : LoadsBig K n) (hB : Basic0 K P T) (ht : t ≤ T) (h : LoadsInv K P t)
    (hpre : ((P t).pre.card : ℝ) ≤ (1 + K.ρ / 2) * K.q n) :
    ((six K P t).card : ℝ) ≤ K.ρ * K.q n / 8 ∧
      ∀ x, ((Nb (TriangleGame.six K P t) x).card : ℝ) ≤ K.q n / Real.log n ^ 2 := by
  refine loads_six hb hB ht (loads_serveOk K P t) fun x => ?_
  have hl := hb.log_ge
  have h1 : ((loadMidAt K P t x).card : ℝ) ≤ (load K P t x).card + (Nb (insert (P t).m (P t).pre) x).card := by
    rw [loads_mid_eq]
    exact_mod_cast card_union_le _ _
  have h2 : ((Nb (insert (P t).m (P t).pre) x).card : ℝ) ≤ 2 * K.q n :=
    le_trans (by exact_mod_cast loads_Nb_card_le _ _) (loads_card_pre hb hpre)
  have h3 := (h.load_le hb x).1
  have h4 : 2 * K.q n / Real.log n ^ 2 ≤ 2 * (K.q n : ℝ) :=
    div_le_self (by positivity) (one_le_pow₀ (by linarith))
  have : (0 : ℝ) ≤ K.q n := Nat.cast_nonneg _
  linarith

theorem loads_inv (hb : LoadsBig K n) (h : Basic0 K P T) : ∀ t ≤ T, LoadsInv K P t := by
  intro t
  have hl := hb.log_ge
  have hell : (0 : ℝ) < elln n := lt_of_lt_of_le (by positivity) hb.ell_ge
  have hq : (0 : ℝ) < K.q n := lt_of_lt_of_le (by positivity) hb.q_ge
  have hρ := K.ρ_pos
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    cases t with
    | zero =>
      refine ⟨fun x => by simp [loadsEnd], ?_, fun x => ?_⟩
      · simp only [loadsPrev, card_empty, Nat.cast_zero]; positivity
      · simp only [loadsPrev, Nb, notMem_empty, filter_false, card_empty, Nat.cast_zero]; positivity
    | succ t =>
      have htT : t < T := ht
      have h6 := (ih t (by omega) (by omega)).six hb h htT.le (h.turn t htT).pre_card
      have hsub := loads_prev_sub (h.turn t htT)
      refine ⟨?_, le_trans (by exact_mod_cast card_le_card hsub) h6.1, fun x => le_trans ?_ (h6.2 x)⟩
      swap
      · exact_mod_cast card_le_card fun y hy => loads_mem_Nb.2 (hsub (loads_mem_Nb.1 hy))
      -- the numbers for the backward induction
      have hΓ : K.Γ n = K.ρ * Real.log n ^ 2 * (Real.log n * K.q n / 16) := by unfold Cst.Γ; ring
      have hρL : 1920 ≤ K.ρ * Real.log n ^ 2 := by
        have := hb.log_ρ
        rw [div_le_iff₀ hρ] at this
        linarith
      have hΓ1 : 120 * (Real.log n * K.q n) ≤ K.Γ n := by
        rw [hΓ]
        have := mul_le_mul_of_nonneg_right hρL (by positivity : 0 ≤ Real.log n * K.q n / 16)
        linarith
      have hΓ2 : 2880 * (K.q n : ℝ) ≤ K.Γ n := by
        have := mul_le_mul_of_nonneg_right hl hq.le
        linarith
      have hΓ0 : 0 < K.Γ n := by linarith
      have hℓq : 2 * (elln n : ℝ) ≤ K.q n :=
        ((ih t (by omega) (by omega)).load_le hb ⟨0, hb.n_pos⟩).2.trans
          (div_le_self hq.le (one_le_pow₀ (by linarith)))
      refine loads_back (Γ := K.Γ n) (D := 5 * K.q n) (fun s y => (loadsEnd K P s y).card)
        (fun s y => (loadMidAt K P s y).card) (served K P) (by exact_mod_cast hell) hΓ0 (by positivity)
        (by linarith) (by linarith) ?_ (fun s _ => loads_serveOk K P s) (fun y => rfl) ?_ ?_
        (fun s hs => (ih s (by omega) (by omega)).le)
      · intro i hi
        have h1 : ((harmonic i : ℚ) : ℝ) ≤ 1 + 2 * Real.log n := by
          refine (harmonic_le_one_add_log i).trans ?_
          rcases Nat.eq_zero_or_pos i with rfl | hi0
          · simp only [Nat.cast_zero, Real.log_zero]; linarith
          · have h2 : i ≤ n ^ 2 := by have := h.turns'; omega
            have h3 : Real.log i ≤ Real.log ((n : ℝ) ^ 2) :=
              Real.log_le_log (by exact_mod_cast hi0) (by exact_mod_cast h2)
            rw [Real.log_pow] at h3
            push_cast at h3
            linarith
        rw [div_mul_eq_mul_div, div_le_one hΓ0]
        have h2 : 8 * (5 * (K.q n : ℝ)) * (harmonic i : ℝ) ≤ 8 * (5 * (K.q n : ℝ)) * (1 + 2 * Real.log n) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        nlinarith
      · intro s _ y
        simp only [loadsEnd]
        split_ifs <;> simp
      · intro s hs
        have hsT : s < T := by omega
        have hi := ih s (by omega) (by omega)
        refine ⟨fun y => ((Nb (loadsPrev P s) y).card : ℝ) + (Nb (insert (P s).m (P s).pre) y).card,
          fun y => by positivity, fun y => ?_, ?_⟩
        · have : (loadMidAt K P s y).card ≤ (loadsEnd K P s y).card +
              ((Nb (loadsPrev P s) y).card + (Nb (insert (P s).m (P s).pre) y).card) := by
            rw [loads_mid_eq, loads_load_eq, ← add_assoc]
            exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
          beta_reduce
          exact_mod_cast this
        · rw [sum_add_distrib]
          have h1 : ∑ y, ((Nb (loadsPrev P s) y).card : ℝ) ≤ 2 * (loadsPrev P s).card := by
            exact_mod_cast loads_sum_Nb (loadsPrev P s)
          have h2 : ∑ y, ((Nb (insert (P s).m (P s).pre) y).card : ℝ) ≤ 2 * (insert (P s).m (P s).pre).card := by
            exact_mod_cast loads_sum_Nb (insert (P s).m (P s).pre)
          have h3 := loads_card_pre (m := (P s).m) hb (h.turn s hsT).pre_card
          have h4 := hi.prev
          have h5 : K.ρ * K.q n ≤ 1 * K.q n := mul_le_mul_of_nonneg_right K.ρ_lt.le hq.le
          linarith

/-- Loads consist of closed pairs. -/
theorem loads_closed (hT : ∀ t < T, TurnOk K P t) : ∀ t ≤ T, ∀ x y, y ∈ load K P t x → s(x, y) ∉ op P t := by
  intro t
  induction t with
  | zero => intro _ x y hy; simp [load] at hy
  | succ t ih =>
    intro ht x y hy hop
    rw [loads_mem_op_succ, (hT t ht).cl_eq] at hop
    obtain ⟨h1, h2⟩ := hop
    rw [mem_insert, mem_union, not_or, not_or] at h2
    rw [loads_load_eq, mem_union, loads_mem_Nb] at hy
    rcases hy with hy | hy
    · simp only [loadsEnd] at hy
      split_ifs at hy
      · simp at hy
      · rw [loads_mid_eq, mem_union, loads_mem_Nb, mem_insert] at hy
        rcases hy with hy | hy | hy
        · exact ih (by omega) x y hy h1
        · exact h2.1 hy
        · exact h2.2.1 hy
    · exact h2.2.2 (loads_prev_sub (hT t ht) hy)

theorem loads_mem_Ot {x y : Fin n} : y ∈ Ot P t x ↔ s(x, y) ∈ op P t := loads_mem_Nb

/-- A pair closed in turn `t` belongs to the load before the services, or it was closed in step (6). -/
theorem loads_lost (K : Cst) {x y : Fin n} (h1 : y ∈ Ot P t x) (h2 : y ∉ Ot P (t + 1) x) :
    y ∈ loadMidAt K P t x ∨ y ∈ Nb (loadsPrev P (t + 1)) x := by
  rw [loads_mem_Ot] at h1 h2
  rw [loads_mem_op_succ, not_and, not_not, mem_insert] at h2
  rw [loads_mid_eq, mem_union, loads_mem_Nb, loads_mem_Nb, mem_insert, loadsPrev, mem_sdiff]
  have := h2 h1
  tauto

/-- The rule of step (6): a pair at a served vertex that stays open sees less than `Θ` of the load. -/
theorem loads_served_lt (h : TurnOk K P t) {x k : Fin n} (hx : x ∈ served K P t) (hk : s(x, k) ∈ op P (t + 1)) :
    ((Nt P (t + 1) k ∩ loadMidAt K P t x).card : ℝ) < Θn n := by
  by_contra hcon
  rw [loads_mem_op_succ, h.cl_eq, mem_insert, mem_union, not_or, not_or] at hk
  refine hk.2.2.2 (loads_mem_six.2 ⟨x, hx, k, ?_, not_lt.1 hcon, rfl⟩)
  rw [mem_sdiff, mem_insert]
  tauto

theorem loads_mem_Ou {x y : Fin n} : y ∈ Ou K P t x ↔ s(x, y) ∈ op P t ∨ y ∈ load K P t x := by
  rw [Ou, mem_union, loads_mem_Ot]

theorem loads_mid_sub_Ou (h : TurnOk K P t) (x : Fin n) : loadMidAt K P t x ⊆ Ou K P t x := by
  intro y hy
  rw [loads_mid_eq, mem_union, loads_mem_Nb, mem_insert] at hy
  rw [loads_mem_Ou]
  rcases hy with hy | hy | hy
  · exact Or.inr hy
  · exact Or.inl (hy ▸ h.maker_mem)
  · exact Or.inl (mem_of_mem_erase (h.pre_sub hy))

theorem loads_six_sub_op {e : Pr n} (he : e ∈ six K P t) : e ∈ op P t \ insert (P t).m (P t).pre := by
  obtain ⟨x, -, k, h1, -, rfl⟩ := loads_mem_six.1 he
  exact h1

theorem loads_Ou_anti (h : TurnOk K P t) (x : Fin n) : Ou K P (t + 1) x ⊆ Ou K P t x := by
  intro y hy
  rw [loads_mem_Ou, loads_load_eq, mem_union, loads_mem_Nb, loads_mem_op_succ] at hy
  rcases hy with hy | hy | hy
  · exact loads_mem_Ou.2 (Or.inl hy.1)
  · simp only [loadsEnd] at hy
    split_ifs at hy
    · simp at hy
    · exact loads_mid_sub_Ou h x hy
  · exact loads_mem_Ou.2 (Or.inl (mem_sdiff.1 (loads_six_sub_op (loads_prev_sub h hy))).1)

theorem loads_Ou_eq (h : TurnOk K P t) {x : Fin n} (hx : x ∉ served K P t) : Ou K P (t + 1) x = Ou K P t x := by
  refine (loads_Ou_anti h x).antisymm fun y hy => ?_
  have hend : loadsEnd K P (t + 1) x = loadMidAt K P t x := ite_eq_right hx
  rw [Ou, loads_load_eq, hend, mem_union, mem_union]
  by_cases h1 : y ∈ Ot P (t + 1) x
  · exact Or.inl h1
  rw [Ou, mem_union] at hy
  rcases hy with hy | hy
  · exact Or.inr (loads_lost K hy h1)
  · refine Or.inr (Or.inl ?_)
    rw [loads_mid_eq]
    exact mem_union_left _ hy

/-- What a service removes from `O^u(x)` is the load. -/
theorem loads_Ou_served (K : Cst) (P : Course (Pr n)) (t : ℕ) (x : Fin n) : Ou K P t x \ Ou K P (t + 1) x ⊆ loadMidAt K P t x := by
  intro y hy
  rw [mem_sdiff, Ou, Ou, loads_load_eq K P (t + 1), mem_union, mem_union, mem_union, not_or, not_or] at hy
  rcases hy.1 with h1 | h1
  · exact (loads_lost K h1 hy.2.1).resolve_right hy.2.2.2
  · rw [loads_mid_eq]
    exact mem_union_left _ h1

theorem loads_Ou_disj (hT : ∀ t < T, TurnOk K P t) (ht : t < T) {x : Fin n} (hx : x ∈ served K P t) :
    Disjoint (loadMidAt K P t x) (Ou K P (t + 1) x) := by
  have h := hT t ht
  rw [disjoint_left]
  intro y h1 h2
  have hend : loadsEnd K P (t + 1) x = ∅ := ite_eq_left hx
  rw [loads_mem_Ou, loads_load_eq, hend, empty_union, loads_mem_Nb, loads_mem_op_succ, h.cl_eq, mem_insert,
    mem_union] at h2
  have h3 : s(x, y) ∈ op P t \ insert (P t).m (P t).pre := by
    rcases h2 with h2 | h2
    · rw [mem_sdiff, mem_insert]; tauto
    · exact loads_six_sub_op (loads_prev_sub h h2)
  rw [mem_sdiff] at h3
  rw [loads_mid_eq, mem_union, loads_mem_Nb] at h1
  rcases h1 with h1 | h1
  · exact loads_closed hT t ht.le x y h1 h3.1
  · exact h3.2 h1

/-- Every service of `x` removes at least `ℓ` elements from `O^u(x)`. -/
theorem loads_serves (hT : ∀ t < T, TurnOk K P t) (x : Fin n) : ∀ t ≤ T,
    elln n * ((range t).filter fun s => x ∈ served K P s).card + (Ou K P t x).card ≤ n := by
  intro t
  induction t with
  | zero =>
    intro _
    simpa using card_le_univ (Ou K P 0 x)
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have h := hT t ht
    rw [range_add_one, filter_insert]
    split_ifs with hx
    · rw [card_insert_of_notMem (by simp)]
      have h2 := (loads_serveOk K P t).ge x hx
      have h3 := card_le_card (union_subset (loads_mid_sub_Ou h x) (loads_Ou_anti h x))
      rw [card_union_of_disjoint (loads_Ou_disj hT ht hx)] at h3
      rw [mul_add, mul_one]
      omega
    · exact (Nat.add_le_add_left (card_le_card (loads_Ou_anti h x)) _).trans h1

/-- Lemma 11 (`B:load`). -/
theorem basic (K : Cst) : ∃ N₀, ∀ n ≥ N₀, ∀ (P : Course (Pr n)) (T : ℕ), Basic0 K P T → Basic K P T := by
  obtain ⟨N₀, hN⟩ := loads_big K
  refine ⟨N₀, fun n hn P T h => ?_⟩
  have hb := hN n hn
  have hinv := loads_inv hb h
  have hl := hb.log_ge
  have hell : (0 : ℝ) < elln n := lt_of_lt_of_le (by positivity) hb.ell_ge
  have hq : (0 : ℝ) < K.q n := lt_of_lt_of_le (by positivity) hb.q_ge
  have hl2 : 0 < Real.log n ^ 2 := by positivity
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have h1 := loads_card_pre (m := (P t).m) hb (h.turn t ht).pre_card
    have h2 := ((hinv t ht.le).six hb h ht.le (h.turn t ht).pre_card).1
    have h3 : ((insert (P t).m (P t).cl).card : ℝ) ≤ (insert (P t).m (P t).pre).card + (six K P t).card := by
      rw [(h.turn t ht).cl_eq, ← insert_union]
      exact_mod_cast card_union_le _ _
    have h4 : K.ρ * K.q n ≤ 1 * K.q n := mul_le_mul_of_nonneg_right K.ρ_lt.le hq.le
    linarith
  · intro t ht _ _ hpre
    exact ((hinv t ht).six hb h ht hpre).1
  · intro t ht x k hk
    have hturn := h.turn t ht
    have hi := hinv (t + 1) ht
    have h2ℓ := (hi.load_le hb x).2
    have h1 : (Nt P t k ∩ Ot P t x) \ (Nt P (t + 1) k ∩ Ot P (t + 1) x) ⊆
        (Nt P (t + 1) k ∩ loadMidAt K P t x) ∪ Nb (loadsPrev P (t + 1)) x := by
      intro y hy
      rw [mem_sdiff, mem_inter, mem_inter, not_and] at hy
      have h2 := loads_Nt_mono P t k hy.1.1
      rw [mem_union, mem_inter]
      exact (loads_lost K hy.1.2 (hy.2 h2)).imp (fun h3 => ⟨h2, h3⟩) id
    have h2 : (((Nt P t k ∩ Ot P t x) \ (Nt P (t + 1) k ∩ Ot P (t + 1) x)).card : ℝ) ≤
        (Nt P (t + 1) k ∩ loadMidAt K P t x).card + (Nb (loadsPrev P (t + 1)) x).card := by
      exact_mod_cast (card_le_card h1).trans (card_union_le _ _)
    have h3 : ((Nt P (t + 1) k ∩ loadMidAt K P t x).card : ℝ) ≤ 2 * (K.q n / Real.log n ^ 2) := by
      by_cases hx : x ∈ served K P t
      · refine (loads_served_lt hturn hx hk).le.trans ?_
        rw [← mul_div_assoc, le_div_iff₀ hl2]
        have h4 : Real.log n ^ 7 ≤ elln n * Real.log n ^ 6 := by
          have : Real.log n ^ 1 ≤ Real.log n ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
          have : Real.log n ≤ elln n := by linarith [hb.ell_ge]
          calc Real.log n ^ 7 = Real.log n * Real.log n ^ 6 := by ring
            _ ≤ _ := by gcongr
        have h5 : Θn n * Real.log n ^ 2 = Real.log n ^ 7 := by unfold Θn; ring
        linarith [hb.q_ge]
      · have hend : loadsEnd K P (t + 1) x = loadMidAt K P t x := ite_eq_right hx
        have h4 : ((loadMidAt K P t x).card : ℝ) ≤ 2 * elln n := by
          rw [← hend]
          exact_mod_cast hi.le x
        have h5 : ((Nt P (t + 1) k ∩ loadMidAt K P t x).card : ℝ) ≤ (loadMidAt K P t x).card := by
          exact_mod_cast card_le_card inter_subset_right
        have : 0 < K.q n / Real.log n ^ 2 := by positivity
        linarith
    have h4 := hi.prev_deg x
    rw [mul_div_assoc]
    linarith
  · intro t _ x k
    refine (card_le_card fun y hy => ?_).trans (loads_Nt_new P t k)
    rw [mem_sdiff, mem_inter, mem_inter, not_and] at hy
    rw [mem_sdiff]
    refine ⟨hy.1.1, fun h1 => hy.2 h1 ?_⟩
    have := hy.1.2
    rw [loads_mem_Ot] at *
    exact (loads_mem_op_succ.1 this).1
  · intro t ht x
    refine le_trans ?_ ((hinv t ht).load_le hb x).1
    refine Nat.cast_le.2 (card_le_card fun y hy => ?_)
    rw [mem_sdiff, Ou, mem_union] at hy
    exact hy.1.resolve_left hy.2
  · exact fun t ht x => loads_Ou_anti (h.turn t ht) x
  · exact fun t ht x hx => loads_Ou_eq (h.turn t ht) hx
  · intro t ht x k hx hk
    refine lt_of_le_of_lt ?_ (loads_served_lt (h.turn t ht) hx hk)
    exact_mod_cast card_le_card (inter_subset_inter_left (loads_Ou_served K P t x))
  · intro x
    have h1 := loads_serves h.turn x T le_rfl
    rw [le_div_iff₀ hell, mul_comm]
    exact_mod_cast (Nat.le_add_right _ _).trans h1

end TriangleGame
