module

public import TriangleGame.Board.EndLarge
public import TriangleGame.Board.EndCst
public import TriangleGame.Board.SysFor
public import TriangleGame.Board.Repair
public import TriangleGame.Board.Strategy
public import TriangleGame.Board.Fast
public import TriangleGame.Board.Sup
public import TriangleGame.Board.Last
public import TriangleGame.Board.Classes
public import TriangleGame.Board.Pair
public import TriangleGame.Board.Nbh
public import TriangleGame.Board.Loads
public import TriangleGame.Board.Sets
public import TriangleGame.Play.Final

/-!
# Conclusion
-/

@[expose] public section

open Finset

namespace TriangleGame

/-- The conclusion of `part2/finite.tex` for one vertex: many partners `y` of `x` had a large `Z` at some time. This
uses step (4) of the strategy. -/
theorem many_large (K : Cst) (Z : Str) : ∃ N₀, ∀ n ≥ N₀, ∀ (P : Course (Pr n)) (T : ℕ), Basic K P T →
    (∀ t < T, StrTurn K Z P t) → ¬ Small K P T →
    ∃ x, (Ot P T x).Nonempty ∧ ∃ Y : Finset (Fin n), K.δ * K.ρ / 160 * n ≤ Y.card ∧
      ∀ y ∈ Y, ∃ t ≤ T, s(x, y) ∈ op P t ∧ 1 - 3 / 4 * K.δ - 2 / K.q n ≤ Zt K P t x y :=
  ⟨1, fun _ hn _ _ hB hs hS => EndPart.many_large_of_pos hn hB hs hS⟩

namespace EndPart

/-- The parameter `μ` of the system is small compared with `δ² ρ²`. -/
theorem exists_mu {δ ρ μ₀ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hμ₀ : 0 < μ₀) :
    ∃ μ > 0, μ ≤ μ₀ ∧ μ ≤ δ / 32 ∧ √μ + 32 / δ * μ < δ * ρ / 160 := by
  set c := δ * ρ / 160 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨min (min μ₀ (δ / 32)) (min ((c / 4) ^ 2) (δ / 32 * (c / 4))), by positivity,
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  set μ := min (min μ₀ (δ / 32)) (min ((c / 4) ^ 2) (δ / 32 * (c / 4)))
  have h1 : √μ ≤ c / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have h2 : 32 / δ * μ ≤ c / 4 := by
    calc 32 / δ * μ ≤ 32 / δ * (δ / 32 * (c / 4)) := by
          gcongr
          exact (min_le_right _ _).trans (min_le_right _ _)
      _ = c / 4 := by field_simp
  linarith

/-- `2 / q` is small for large `n`. -/
theorem two_div_q (K : Cst) {ε : ℝ} (hε : 0 < ε) : ∃ N₀, ∀ n ≥ N₀, 2 / (K.q n : ℝ) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 / ε) ^ 2)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : (2 / ε) ^ 2 < K.β * n := hN.trans_le (by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [K.β_gt, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have h2 : 2 / ε < K.q n := (Real.lt_sqrt_of_sq_lt h1).trans_le (Nat.le_ceil _)
  have h3 : (0 : ℝ) < K.q n := lt_trans (by positivity) h2
  rw [div_lt_iff₀ hε] at h2
  rwa [div_lt_iff₀ h3, mul_comm]

end EndPart

open EndPart in
/-- For large `n` no open pair ever has a large `Z`. (The facts `Basic` are part of the conclusion, because the bound
for the number of claims in the next turn needs them.) -/
theorem never (K : Cst) (h : ℝ → ℝ) (ζ : ℝ) (hζ : ζ = √(1 - 2 / (1 + K.β / 2))) (hrow : RowAt h ζ K.δ)
    (hbh : ∀ x, 0 ≤ x → x ≤ 1 - ζ → K.hb x = h x) :
    ∃ Z : Str, ∃ fam : ∀ n, TestFam50 n, ∃ N₀, ∀ n ≥ N₀, ∀ (P : Course (Pr n)) (T : ℕ), Core K P T →
      (∀ t < T, StrTurn K Z P t) → (fam n).Cal K P T → Basic K P T ∧ Small K P T := by
  -- The constants that depend only on `K`.
  obtain ⟨R₀, -, μ₀, hμ₀, hrep⟩ := repair h K.hb K.β K.C₀ K.η K.δ ζ K.β_gt (C₀_pos K) K.η_pos
    (by linarith [K.η_le]) K.δ_pos hζ hrow hbh K.hb_lip K.hb_nonneg
  obtain ⟨C₁, hC₁, last⟩ := lastOk K
  obtain ⟨C₂, hC₂, srep⟩ := srepOk K
  obtain ⟨C₃, hC₃, sup⟩ := supOk K
  choose CR hCR avg using avgOk K
  have hcls : ∀ (R : ℕ) (γ : ℝ), ∃ M > 0, 0 < R → 0 < γ → ∀ Z : Str, Z.R = R → Z.γ = γ →
      Z.M = M → ∀ (n : ℕ) (P : Course (Pr n)) (T : ℕ), Basic K P T → ∀ s ≤ T, ClsOk K Z P s (cls K Z P s) := by
    intro R γ
    by_cases hR : 0 < R <;> by_cases hγ : 0 < γ
    · obtain ⟨M, hM, h⟩ := clsOk K R γ hR hγ
      exact ⟨M, hM, fun _ _ => h⟩
    all_goals exact ⟨1, one_pos, fun h1 h2 => by tauto⟩
  choose Mf hM hcls using hcls
  obtain ⟨ν₀, hν₀, fast⟩ := fastOk K
  obtain ⟨μ, hμ, hμ1, hμ2, hμ3⟩ := exists_mu K.δ_pos K.ρ_pos hμ₀
  -- The numbers `R, M, γ, ξ, ν`.
  set C := max C₁ (max C₂ C₃)
  have hC1 : C₁ ≤ C := le_max_left _ _
  have hC2 : C₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC3 : C₃ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨R₁, hsys⟩ := sysFor K C CR Mf (hC₁.trans_le hC1) hCR hM μ hμ ν₀ hν₀
  obtain ⟨Z, hZR, hZM, hZν, ε, hε, N₁, hsys⟩ := hsys (max R₁ ⌈R₀⌉₊) (le_max_left _ _)
  have hR₀ : R₀ ≤ Z.R := (Nat.le_ceil _).trans (by rw [hZR]; exact_mod_cast le_max_right _ _)
  rw [← hZR] at hsys
  replace hcls := hcls Z.R Z.γ Z.R_pos Z.γ_pos Z rfl rfl (hZR ▸ hZM)
  -- The errors, and the families of tests.
  obtain ⟨N₂, fast⟩ := fast Z hZν
  obtain ⟨ε₁, hε₁, N₃, flag⟩ := flagOk K Z
  obtain ⟨N₄, clean⟩ := clean_of_isS0 K Z
  obtain ⟨N₅, avg⟩ := avg Z.R Z rfl ε hε
  obtain ⟨ε₂, hε₂, N₆, sup⟩ := sup Z C₁ ε hε
  obtain ⟨F₁, last⟩ := last Z
  obtain ⟨ε₃, hε₃, N₇, last⟩ := last (min ε ε₂) (by positivity)
  obtain ⟨ε₄, hε₄, N₈, srep⟩ := srep Z.R Z.R_pos ε hε
  obtain ⟨F₂, bulk⟩ := bulkOk K Z.R Z.R_pos
  obtain ⟨ε₅, hε₅, N₉, bulk⟩ := bulk (min ε ε₁) (by positivity)
  obtain ⟨F₃, pair⟩ := pairOk K
  obtain ⟨ε₆, hε₆, N₁₀, pair⟩ := pair (min ε ε₁) (by positivity)
  obtain ⟨F₄, nbh⟩ := nbhOk K
  obtain ⟨N₁₁, nbh⟩ := nbh (min (min ε₁ ε₂) (min (min ε₃ ε₄) (min ε₅ ε₆))) (by positivity)
  obtain ⟨F₅, lev⟩ := levOk K
  obtain ⟨N₁₂, lev⟩ := lev ε hε
  obtain ⟨F₆, N₁₃, bas0⟩ := basic0 K
  obtain ⟨N₁₄, bas⟩ := basic K
  obtain ⟨N₁₅, hq⟩ := two_div_q K (ε := K.δ / 16) (by linarith [K.δ_pos])
  refine ⟨Z, fun n => TestFam50.union (k := 6) (by norm_num) ![F₁ n, F₂ n, F₃ n, F₄ n, F₅ n, F₆ n],
    1 + N₁ + N₂ + N₃ + N₄ + N₅ + N₆ + N₇ + N₈ + N₉ + N₁₀ + N₁₁ + N₁₂ + N₁₃ + N₁₄ + N₁₅, ?_⟩
  intro n hn P T hcore hstr hcal
  replace hcal := TestFam50.cal_union K _ _ P T hcal
  have c1 : (F₁ n).Cal K P T := hcal 0
  have c2 : (F₂ n).Cal K P T := hcal 1
  have c3 : (F₃ n).Cal K P T := hcal 2
  have c4 : (F₄ n).Cal K P T := hcal 3
  have c5 : (F₅ n).Cal K P T := hcal 4
  have c6 : (F₆ n).Cal K P T := hcal 5
  have hn0 : 0 < n := by omega
  have b0 : Basic0 K P T := bas0 n (by omega) P T hcore c6
  have b : Basic K P T := bas n (by omega) P T b0
  refine ⟨b, ?_⟩
  obtain rfl | hT := Nat.eq_zero_or_pos T
  · exact small_zero K P
  by_contra hS
  obtain ⟨x, hx, Y, hY, hYZ⟩ := many_large_of_pos hn0 b hstr hS
  obtain ⟨s0, hs0, hs⟩ := exists_isS0 K Z hn0 hT
  -- The statements about large sets.
  have n0 := nbh n (by omega) P T b c4
  have hb0 := bulk n (by omega) P T b (nbhOk_mono (by simp) n0) c2
  have hp0 := pair n (by omega) P T b (nbhOk_mono (by simp) n0) c3
  have hf := fast n (by omega) P T b hstr
  have hfl := flag n (by omega) P T b (nbhOk_mono (by simp) n0) (bulkOk_mono (min_le_right _ _) hb0)
    (pairOk_mono (min_le_right _ _) hp0) hstr
  -- The vertex `x`.
  have hcl := clean n (by omega) P T s0 b hfl hs x hx
  have hl := last n (by omega) P T s0 b (nbhOk_mono (by simp) n0) hf c1 hs x hx hcl
  have hsu := sup n (by omega) P T s0 b (nbhOk_mono (by simp) n0) hs x hcl
    (lastOk_mono le_rfl (min_le_right _ _) hl)
  have hsf := hsys n (by omega) P T s0 b (lev n (by omega) P T b0 c5) (bulkOk_mono (min_le_left _ _) hb0)
    (pairOk_mono (min_le_left _ _) hp0)
    (srepOk_mono hC2 le_rfl (srep n (by omega) P T b (nbhOk_mono (by simp) n0))) hs
    (avg n (by omega) P T s0 b hs (hcls n P T b s0 hs0)) x hcl
    (lastOk_mono hC1 (min_le_left _ _) hl) (supOk_mono hC3 le_rfl hsu)
  exact sysFor_absurd hn0 hμ hμ2 hμ3 (hq n (by omega)) hR₀
    (fun κ _ _ s hR hOk J hJ => hrep κ s μ hμ hμ1 hR hOk J hJ) hsf Y hY hYZ

open EndPart in
/-- The upper bound of the theorem follows from Theorem 2 of the text. -/
theorem upperBound_of_rowTheorem (hrow : RowTheorem hfun) : UpperBound := by
  intro ε hε
  obtain ⟨K, ζ, hζ, hR, hbh, hK⟩ := exists_cst hrow hε
  obtain ⟨Z, fam, N₁, hnever⟩ := never K hfun ζ hζ hR hbh
  obtain ⟨N₂, hstr⟩ := strategy K Z fam
  obtain ⟨N₃, hq⟩ := q_bound K hK
  refine ⟨max N₁ (max N₂ N₃), fun n hn q hnq => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨resp, had, hm, hcl, hresp⟩ := hstr n hn.2.1
  -- As long as there is an open pair, no open pair has a large `Z`.
  have key : ∀ (P : Course (Pr n)) (T : ℕ), Follows (Erdos778.boardEdges n) resp P T →
      Small K P T ∧ ((op P T).Nonempty → Basic K P T) := by
    intro P T
    induction T using Nat.strong_induction_on with
    | _ T ih =>
    intro hP
    have hsm : ∀ t < T, Small K P t := fun t ht => (ih t ht (hP.mono ht.le)).1
    by_cases hne : (op P T).Nonempty
    · have hc : Core K P T := ⟨hne, hsm, fun t ht => ((hresp P T hP).1 t ht (hsm t ht)).1⟩
      have := hnever n hn.1 P T hc (fun t ht => ((hresp P T hP).1 t ht (hsm t ht)).2) ((hresp P T hP).2 hc)
      exact ⟨this.2, fun _ => this.1⟩
    · exact ⟨fun x y h => absurd ⟨_, h⟩ hne, fun h => absurd h hne⟩
  have hturn : ∀ (P : Course (Pr n)) (T : ℕ), Follows (Erdos778.boardEdges n) resp P T → ∀ t < T, TurnOk K P t :=
    fun P T hP t ht => ((hresp P T hP).1 t ht (key P t (hP.mono ht.le)).1).1
  refine not_makerWins_of_course n q resp had hm (fun P T hP e he => ⟨hcl P T e he, ?_⟩)
    fun P T hP => cliqueFree_of_turnOk K P T (hturn P T hP)
  -- The number of claims in one turn, seen in the play with one more turn.
  have h' : ∀ s < T, P s = Function.update P T (resp P T e) s := fun s hs => by
    rw [Function.update_of_ne hs.ne]
  have hP' := Follows.extend had hm hP he
  set P' := Function.update P T (resp P T e) with hP'def
  have hPT : P' T = resp P T e := Function.update_self ..
  have ho : op P' T = op P T := (opn_congr h').symm
  have ht := hturn P' (T + 1) hP' T T.lt_succ_self
  have hB : Basic K P' T := (key P' T (hP'.mono T.le_succ)).2 (ho ▸ ⟨e, he⟩)
  have h6 := hB.six_card T le_rfl ht.maker_mem ht.pre_sub ht.pre_card
  have h7 : ((P' T).cl.card : ℝ) ≤ (P' T).pre.card + (six K P' T).card := by
    rw [ht.cl_eq]; exact_mod_cast card_union_le _ _
  have h8 := ht.pre_card
  have h9 := K.ρ_pos
  have h10 : (0 : ℝ) ≤ K.ρ * K.q n := by positivity
  rw [hPT] at h7
  have h11 := hq n hn.2.2
  have : ((resp P T e).cl.card : ℝ) ≤ q := by rw [hPT] at h8; linarith
  exact_mod_cast this

end TriangleGame
