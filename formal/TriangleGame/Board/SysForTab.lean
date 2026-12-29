module

public import TriangleGame.Board.SysForErr

/-!
# The requirements (S1) and (S2) for the table of the averages
-/

@[expose] public section

open Finset

namespace TriangleGame.SysForAux

variable {n M : ℕ} (f : Fin n → Fin M) (x₀ : Fin n) {K : Cst} {Z : Str} {P : Course (Pr n)} {T : ℕ}

theorem sum_ms_av_le {W : Fin n → Fin n → ℝ} {c : ℝ} (h : ∀ x, ∑ y, W x y ≤ c * n) (a : Option (Kp f)) :
    ∑ B, ms f B * av (row f x₀ a) (row f x₀ (some B)) W ≤ c := by
  have h1 := errOf_row (f := f) (x₀ := x₀) (E := fun _ _ => 0) (w := fun _ => W) (c' := c) (fun _ _ => rfl)
    (fun _ => h) a
  simp only [errOf, zero_add] at h1
  exact h1

theorem av_sub (A B : Finset (Fin n)) (W W' : Fin n → Fin n → ℝ) :
    av A B W - av A B W' = av A B fun x y => W x y - W' x y := by
  unfold av; rw [← sub_div]; simp only [sum_sub_distrib]

theorem sum_strip (hB : Basic K P T) (x : Fin n) (i : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ y, (if y ∈ strip K Z.R P T x i then c else 0) ≤ c * (n / Z.R + 3 * K.q n) := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, filter_mem_eq_inter, univ_inter]
  exact mul_le_mul_of_nonneg_left (strip_card hB Z.R_pos x i) hc

theorem R_pos' (Z : Str) : (0 : ℝ) < Z.R := by exact_mod_cast Z.R_pos

/-- `3 (C₀ + 1) q R ≤ n`: the pairs closed in a single turn are few compared with a cell. -/
def LargeR (K : Cst) (Z : Str) (n : ℕ) : Prop := 3 * (K.C₀ + 1) * K.q n * Z.R ≤ n

variable {f x₀}

theorem step_le {c : ℝ} (hc' : c ≤ K.C₀ + 1) (hL : LargeR K Z n) :
    c * (n / Z.R + 3 * K.q n) ≤ (c + 1) / Z.R * n := by
  have hR := R_pos' Z
  have h1 : 3 * c * K.q n ≤ n / Z.R := by
    rw [le_div_iff₀ hR]
    refine le_trans ?_ hL
    gcongr
  calc c * (n / Z.R + 3 * K.q n) = c * (n / Z.R) + 3 * c * K.q n := by ring
    _ ≤ c * (n / Z.R) + n / Z.R := by gcongr
    _ = _ := by ring

variable {e : Option (Kp f) → Kp f → ℝ} {e' : Option (Kp f) → ℕ → Kp f → ℝ} {eh : Option (Kp f) → ℝ}

theorem tab_D_cell (hB : Basic K P T) (hL : LargeR K Z n) (a : Option (Kp f)) (i : ℕ) :
    ∑ B, ms f B * ((tab f x₀ K Z P T e e' eh).Dle a B i - (tab f x₀ K Z P T e e' eh).Dle a B (i - 1)) ≤
      (K.C₀ + 2) / Z.R := by
  simp only [tab_Dle f x₀ hB, av_sub]
  have hc := C₀_pos K
  have hR := R_pos' Z
  refine sum_ms_av_le f x₀ (fun x => (sum_le_sum fun y _ => Dle_step hB Z.R i x y).trans ?_) a
  refine (sum_strip hB x i hc.le).trans ((step_le (by linarith) hL).trans ?_)
  gcongr; linarith

theorem tab_H_cell (hB : Basic K P T) (hL : LargeR K Z n) (a : Option (Kp f)) (i : ℕ) :
    ∑ B, ms f B * ((tab f x₀ K Z P T e e' eh).H a B (i - 1) - (tab f x₀ K Z P T e e' eh).H a B i) ≤
      (K.C₀ + 2) / Z.R := by
  simp only [tab, av_sub]
  have hc := C₀_pos K
  have hR := R_pos' Z
  refine sum_ms_av_le f x₀ (fun x => (sum_le_sum fun y _ => Hi_step Z.R i x y).trans ?_) a
  refine (sum_strip hB x i zero_le_one).trans ((step_le (K := K) (by linarith) hL).trans ?_)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hR.le) (by positivity)

theorem tab_D_le (hB : Basic K P T) (a : Option (Kp f)) (B : Kp f) (i : ℕ) :
    (tab f x₀ K Z P T e e' eh).Dle a B i ≤ K.C₀ := by
  rw [tab_Dle f x₀ hB]
  refine (av_mono fun x _ y _ => Dle_le hB Z.R i x y).trans (le_of_eq ?_)
  exact av_const (row_nonempty _ _ _) (row_nonempty _ _ _) _

theorem tab_H_le (a : Option (Kp f)) (B : Kp f) (i : ℕ) : (tab f x₀ K Z P T e e' eh).H a B i ≤ 1 := by
  refine (av_mono fun x _ y _ => Hi_le_one K Z.R P T i x y).trans (le_of_eq ?_)
  exact av_const (row_nonempty _ _ _) (row_nonempty _ _ _) _

theorem tab_H_nonneg (a : Option (Kp f)) (B : Kp f) (i : ℕ) : 0 ≤ (tab f x₀ K Z P T e e' eh).H a B i :=
  av_nonneg _ _ (Hi_nonneg _ _ _ _ _)

theorem tab_D_nonneg (a : Option (Kp f)) (B : Kp f) (i j : ℕ) : 0 ≤ (tab f x₀ K Z P T e e' eh).D a B i j :=
  av_nonneg _ _ (Dij_nonneg _ _ _ _ _ _)

theorem tab_H_zero (a : Option (Kp f)) (B : Kp f) : (tab f x₀ K Z P T e e' eh).H a B 0 = 1 := by
  have h : Hi K Z.R P T 0 = fun _ _ => 1 := by funext x y; exact Hi_zero _ _ _ _ _ _
  simp only [tab, h]
  exact av_const (row_nonempty _ _ _) (row_nonempty _ _ _) _

theorem tab_H_anti (a : Option (Kp f)) (B : Kp f) : Antitone ((tab f x₀ K Z P T e e' eh).H a B) :=
  fun _ _ hij => av_mono fun x _ y _ => Hi_anti K Z.R P T x y hij

/-! ### Times -/

theorem tab_τ_le {a : Option (Kp f)} {x : Fin n} (hx : x ∈ row f x₀ a) (i : ℕ) :
    (tab f x₀ K Z P T e e' eh).τ a i ≤ tau K Z.R P T x i := inf'_le _ hx

theorem exists_τ (a : Option (Kp f)) (i : ℕ) :
    ∃ x ∈ row f x₀ a, (tab f x₀ K Z P T e e' eh).τ a i = tau K Z.R P T x i :=
  exists_mem_eq_inf' (row_nonempty f x₀ a) _

theorem tab_τ_zero (a : Option (Kp f)) : (tab f x₀ K Z P T e e' eh).τ a 0 = 0 := by
  obtain ⟨x, -, h⟩ := exists_τ (x₀ := x₀) (K := K) (Z := Z) (P := P) (T := T) (e := e) (e' := e') (eh := eh) a 0
  rw [h, tau, tauN_zero]; simp

theorem tab_τ_mono (a : Option (Kp f)) (i : ℕ) :
    (tab f x₀ K Z P T e e' eh).τ a (i - 1) ≤ (tab f x₀ K Z P T e e' eh).τ a i := by
  obtain ⟨x, hx, h⟩ := exists_τ (x₀ := x₀) (K := K) (Z := Z) (P := P) (T := T) (e := e) (e' := e') (eh := eh) a i
  rw [h]
  refine (tab_τ_le hx _).trans ?_
  unfold tau
  gcongr
  exact tauN_mono _ _ _ _ _ (Nat.sub_le _ _)

theorem q_pos' (K : Cst) (hn : 0 < n) : 0 < K.q n := by
  have h1 : 0 < K.β := by linarith [K.β_gt]
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn
  exact Nat.ceil_pos.2 (Real.sqrt_pos.2 (by positivity))

theorem inv_nq_le (hn : 0 < n) (hL : LargeR K Z n) : 1 / ((n : ℝ) * K.q n) ≤ 1 / Z.R := by
  have hR := R_pos' Z
  have hc := C₀_pos K
  have hq : (1 : ℝ) ≤ K.q n := by exact_mod_cast q_pos' K hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine one_div_le_one_div_of_le hR ?_
  calc (Z.R : ℝ) ≤ 3 * (K.C₀ + 1) * K.q n * Z.R := by
        refine le_mul_of_one_le_left hR.le ?_
        nlinarith
    _ ≤ n := hL
    _ ≤ n * K.q n := le_mul_of_one_le_right hn'.le hq

theorem tab_τ_step (hB : Basic K P T) (hL : LargeR K Z n) (a : Option (Kp f)) {i : ℕ} (hi : 1 ≤ i) :
    (tab f x₀ K Z P T e e' eh).τ a i ≤ (tab f x₀ K Z P T e e' eh).τ a (i - 1) + 2 / Z.R := by
  obtain ⟨x, hx, h⟩ := exists_τ (x₀ := x₀) (K := K) (Z := Z) (P := P) (T := T) (e := e) (e' := e') (eh := eh) a (i - 1)
  rw [h]
  have h1 := tau_step hB Z.R_pos (q_pos' K x₀.pos) x hi
  have h2 := inv_nq_le (K := K) x₀.pos hL
  have h3 := tab_τ_le (K := K) (Z := Z) (P := P) (T := T) (e := e) (e' := e') (eh := eh) hx i
  have h4 : (2 : ℝ) / Z.R = 1 / Z.R + 1 / Z.R := by ring
  linarith

/-- Inside a class the times differ by at most `1/R`. -/
def TauNear (f : Fin n → Fin M) (K : Cst) (Z : Str) (P : Course (Pr n)) (T : ℕ) : Prop :=
  ∀ x x', f x = f x' → ∀ i ≤ Z.N K, tau K Z.R P T x i ≤ tau K Z.R P T x' i + 1 / Z.R

theorem le_tab_τ (hτ : TauNear f K Z P T) {a : Option (Kp f)} {x : Fin n} (hx : x ∈ row f x₀ a) {i : ℕ}
    (hi : i ≤ Z.N K) : tau K Z.R P T x i ≤ (tab f x₀ K Z P T e e' eh).τ a i + 1 / Z.R := by
  obtain ⟨x', hx', h⟩ := exists_τ (x₀ := x₀) (K := K) (Z := Z) (P := P) (T := T) (e := e) (e' := e') (eh := eh) a i
  rw [h]
  refine hτ x x' ?_ i hi
  cases a with
  | none => rw [(mem_row_none f x₀).1 hx, (mem_row_none f x₀).1 hx']
  | some A =>
    have h1 := ((mem_row_some f x₀).1 hx).trans ((mem_row_some f x₀).1 hx').symm
    exact congrArg Subtype.val h1

/-- The cells of two clocks at the same time are compatible, formula (`comp`). -/
theorem tab_compat (hB : Basic K P T) (hτ : TauNear f K Z P T) {a : Option (Kp f)} {B : Kp f} {x y : Fin n}
    (hx : x ∈ row f x₀ a) (hy : y ∈ row f x₀ (some B)) {t : ℕ} (ht : t ≤ T) :
    (tab f x₀ K Z P T e e' eh).Compat a B (cl K Z.R P t x) (cl K Z.R P t y) := by
  have h1 : ∀ z, tau K Z.R P T z (cl K Z.R P t z - 1) ≤ t / (n * K.q n) := fun z => by
    unfold tau; gcongr; exact tau_le_of_cl
  have h2 : ∀ z, t / (n * K.q n) ≤ tau K Z.R P T z (cl K Z.R P t z) := fun z => by
    unfold tau; gcongr; exact le_tauN ht le_rfl
  exact ⟨((tab_τ_le hx _).trans ((h1 x).trans (h2 y))).trans (le_tab_τ hτ hy (cl_le_N hB Z ht y)),
    ((tab_τ_le hy _).trans ((h1 y).trans (h2 x))).trans (le_tab_τ hτ hx (cl_le_N hB Z ht x))⟩

theorem tab_compat_of_pos (hB : Basic K P T) (hτ : TauNear f K Z P T) {a : Option (Kp f)} {B : Kp f} {i j : ℕ}
    (h : 0 < (tab f x₀ K Z P T e e' eh).D a B i j) : (tab f x₀ K Z P T e e' eh).Compat a B i j := by
  by_contra hc
  refine h.ne' ?_
  simp only [tab, av]
  rw [sum_eq_zero, zero_div]
  intro x hx
  refine sum_eq_zero fun y hy => ?_
  refine sum_eq_zero fun s hs => ite_eq_right ?_
  rintro ⟨-, rfl, rfl⟩
  exact hc (tab_compat hB hτ hx hy (mem_range.1 hs).le)

end TriangleGame.SysForAux
