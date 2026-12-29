module

public import TriangleGame.Board.Flags

/-!
# The position at time `t` depends only on the turns before `t`

Two courses that agree in the turns before `t` have the same open pairs, loads, classes and flags at time `t`.
-/

@[expose] public section

open Finset

namespace TriangleGame

variable {n : ℕ} {P P' : Course (Pr n)} {t : ℕ}

theorem strat_op_succ (P : Course (Pr n)) (t : ℕ) :
    op P (t + 1) = op P t \ insert (P t).m (P t).cl := by
  ext x
  simp only [op, opn, closedAt, range_add_one, biUnion_insert, mem_sdiff, mem_union]
  tauto

theorem strat_op_anti (P : Course (Pr n)) {s t : ℕ} (h : s ≤ t) : op P t ⊆ op P s :=
  Calibration.opn_anti _ P h

theorem strat_op (h : ∀ s < t, P s = P' s) : op P t = op P' t := opn_congr h

theorem strat_Nt (h : ∀ s < t, P s = P' s) : Nt P t = Nt P' t := by
  funext x; rw [Nt, Nt, redAt_congr h]

theorem strat_Ot (h : ∀ s < t, P s = P' s) : Ot P t = Ot P' t := by
  funext x; rw [Ot, Ot, strat_op h]

theorem strat_St (K : Cst) (h : ∀ s < t, P s = P' s) : St K P t = St K P' t := by
  funext x y; rw [St, St, strat_op h, redAt_congr h]

theorem strat_clk (K : Cst) (h : ∀ s < t, P s = P' s) : clk K P t = clk K P' t := by
  funext x; rw [clk, clk, strat_Nt h, strat_Ot h]

theorem strat_cl (K : Cst) (R : ℕ) (h : ∀ s < t, P s = P' s) : cl K R P t = cl K R P' t := by
  funext x; rw [cl, cl, strat_clk K h]

theorem strat_tau (K : Cst) (R : ℕ) (h : ∀ s < t, P s = P' s) : tau K R P t = tau K R P' t := by
  funext x i
  rw [tau, tau, tauN, tauN]
  congr 3
  refine filter_congr fun s hs => ?_
  rw [strat_cl K R fun u hu => h u (by have := mem_range.1 hs; omega)]

theorem strat_gs (K : Cst) {s : ℕ} (h : P s = P' s) : gs K P s = gs K P' s := by
  rw [gs, gs, gw, gw, h]

theorem strat_Dt (K : Cst) (h : ∀ s < t, P s = P' s) : Dt K P t = Dt K P' t := by
  funext x y
  refine sum_congr rfl fun s hs => ?_
  rw [strat_gs K (h s (mem_range.1 hs)), h s (mem_range.1 hs)]

theorem strat_Dij (K : Cst) (R : ℕ) (h : ∀ s < t, P s = P' s) : Dij K R P t = Dij K R P' t := by
  funext i j x y
  refine sum_congr rfl fun s hs => ?_
  have hs := mem_range.1 hs
  rw [strat_gs K (h s hs), h s hs, strat_cl K R fun u hu => h u (hu.trans hs)]

theorem strat_Hi (K : Cst) (R : ℕ) (h : ∀ s < t, P s = P' s) : Hi K R P t = Hi K R P' t := by
  funext i x y
  have e : (∃ s < t, s(x, y) ∈ insert (P s).m (P s).cl ∧ cl K R P s x ≤ i) ↔
      ∃ s < t, s(x, y) ∈ insert (P' s).m (P' s).cl ∧ cl K R P' s x ≤ i := by
    refine exists_congr fun s => and_congr_right fun hs => ?_
    rw [h s hs, strat_cl K R fun u hu => h u (hu.trans hs)]
  simp only [Hi, e]

theorem strat_Wt (K : Cst) (h : ∀ s < t, P s = P' s) : Wt K P t = Wt K P' t := by
  funext x y; rw [Wt, Wt, Qt, Qt, strat_Dt K h]

theorem strat_DelF (K : Cst) (R : ℕ) (h : ∀ s < t, P s = P' s) : DelF K R P t = DelF K R P' t := by
  funext Y x i j
  rw [DelF, DelF]
  congr 1
  refine sum_congr rfl fun s hs => sum_congr rfl fun y _ => ?_
  have hs := mem_range.1 hs
  have h' : ∀ u < s, P u = P' u := fun u hu => h u (hu.trans hs)
  rw [strat_gs K (h s hs), h s hs, strat_cl K R h', strat_St K h']

theorem strat_DelA (K : Cst) (R : ℕ) (h : ∀ s < t, P s = P' s) : DelA K R P t = DelA K R P' t := by
  funext Y x i
  rw [DelA, DelA]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  have hs := mem_range.1 hs
  have h' : ∀ u < s, P u = P' u := fun u hu => h u (hu.trans hs)
  rw [strat_gs K (h s hs), hitBy, hitBy, h s hs, strat_cl K R h', strat_Dt K h', strat_Nt h', strat_Ot h']

theorem strat_cls (K : Cst) (Z : Str) (h : ∀ s < t, P s = P' s) : cls K Z P t = cls K Z P' t := by
  have e : ClsOk K Z P t = ClsOk K Z P' t := by
    funext f
    rw [ClsOk, ClsOk, strat_tau K Z.R h, strat_Hi K Z.R h, strat_Dij K Z.R h]
  unfold cls; rw [e]

theorem strat_clsSet (K : Cst) (Z : Str) (h : ∀ s < t, P s = P' s) : clsSet K Z P t = clsSet K Z P' t := by
  funext J; rw [clsSet, clsSet, strat_cls K Z h]

private theorem strat_clean_imp (K : Cst) (Z : Str) (h : ∀ s < t, P s = P' s) {x : Fin n}
    (H : Clean K Z P t x) : Clean K Z P' t x := by
  have h' : ∀ u ≤ t, ∀ s < u, P s = P' s := fun u hu s hs => h s (hs.trans_le hu)
  refine ⟨fun r hr => ?_, fun J i hi j hj => ?_, fun J s hs => ?_⟩
  · refine le_of_eq_of_le (sum_congr rfl fun y _ => ?_) (H.f1 r hr)
    rw [strat_Nt (h' _ (hr y)), strat_Ot (h' _ (hr y)), strat_Dt K (h' _ (hr y))]
  · have := H.f2 J i hi j hj
    rwa [strat_DelF K Z.R h, strat_DelA K Z.R h, strat_clsSet K Z h] at this
  · have := H.f3 J s hs
    rwa [strat_Wt K (h' s hs), strat_Ot (h' s hs), strat_clsSet K Z h] at this

/-- The flags of a checkpoint depend only on the turns before the checkpoint. -/
theorem strat_clean (K : Cst) (Z : Str) (h : ∀ s < t, P s = P' s) (x : Fin n) :
    Clean K Z P t x ↔ Clean K Z P' t x :=
  ⟨strat_clean_imp K Z h, strat_clean_imp K Z fun s hs => (h s hs).symm⟩

theorem strat_load (K : Cst) : ∀ {t : ℕ}, (∀ s < t, P s = P' s) → load K P t = load K P' t
  | 0, _ => rfl
  | t + 1, h => by
    funext x
    rw [load, load, h t t.lt_succ_self, strat_load K fun s hs => h s (hs.trans t.lt_succ_self)]

/-- The number of plays depends only on Maker's pairs. -/
theorem strat_plays {a b : ℕ} (h : ∀ s < b, (P s).m = (P' s).m) : plays P a b = plays P' a b := by
  funext v
  rw [plays, plays]
  congr 1
  refine filter_congr fun s hs => ?_
  rw [h s (mem_Ico.1 hs).2]

theorem strat_isFast (K : Cst) (Z : Str) {w : ℕ} (h : ∀ s < t + 1, (P s).m = (P' s).m) :
    IsFast K Z P w t = IsFast K Z P' w t := by
  funext v z; rw [IsFast, IsFast, strat_plays h]

end TriangleGame
