import TriangleGame.Row.Defs
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The multipliers and the inequality for one kind (Appendix A of the text)

The numbers are those of `simplify/v2/check/table.txt`. `KindBound L` is the inequality that a computer has to
check for a line `L` of the table. It is stated with a multiplier `w` for the balance `r + f = e^{-U}` of the free
claims of the row `a`, and `w'` for the row `b`. So the plays may be distributed over the levels in any way.
-/

namespace TriangleGame.Row

/-- The seven multipliers of one row. -/
structure Side where
  K : ℚ
  om : ℚ
  al : ℚ
  al1 : ℚ
  ga : ℚ
  l : ℚ
  z : ℚ

structure Line where
  y0 : ℚ
  a : Side
  b : Side

namespace Side

variable (s : Side)

/-- `σ = α - ω - ℓ/√6`. -/
noncomputable def sg : ℝ := s.al - s.om - s.l / √6

/-- `N(g) = 1 - g - γ L(g)` with `L(g) = g ln (1/g)`. -/
noncomputable def N (g : ℝ) : ℝ := 1 - g - s.ga * Real.negMulLog g

/-- `2ρT(t,ρ)`: what a play at level `t` with `ρ_t = ρ` contributes, if the partner's share for the other row is
`g`. -/
noncomputable def br (t ρ g : ℝ) : ℝ :=
  (s.K - s.al) * (t * (1 - t)) - s.N g + 2 * s.al1 * (1 - g) * max (1 - t - ρ) 0
    - 2 * s.sg * max (ρ - 1 + t) 0

/-- The terms of the row that do not depend on its plays: `q` is the density `D` of the other row. -/
noncomputable def rest (w q f U V : ℝ) : ℝ :=
  s.al * (1 - f) - s.om * max (s.z * U - 7 * s.z ^ 2) 0 - s.l * U
    - s.al1 * (Real.exp (-V) - Real.exp (-U)) - s.ga * q * V + w * (Real.exp (-U) - f)

/-- The function `Φ` of the text. -/
noncomputable def Phi (x : ℝ) : ℝ :=
  x - s.al * (2 * x - x ^ 2) + s.l * (2 * x - x ^ 2 / √6) - (s.K - s.al) * (x ^ 2 / 2 - x ^ 3 / 3)

/-- The conditions on the multipliers (`A:cond`). -/
structure Cond : Prop where
  om_nonneg : 0 ≤ s.om
  al1_pos : 0 < s.al1
  ga_nonneg : 0 ≤ s.ga
  l_nonneg : 0 ≤ s.l
  z_pos : 0 < s.z
  K_ge : s.al ≤ s.K
  sg_ge : (s.al1 : ℝ) ≤ s.sg
  sg_ge' : ((s.K : ℝ) - s.al) / 2 ≤ s.sg
  ga_le : s.ga + 2 * s.al1 ≤ 1

end Side

/-- The inequality for one kind: `p`, `q` are the densities `D` of the rows `a`, `b` at this kind, `f`, `g` the
numbers `H` of `a` and `b`. -/
def KindBound (L : Line) : Prop :=
  ∀ p q f g : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ f → f ≤ 1 → 0 ≤ g → g ≤ 1 → ∃ w w' s s' : ℝ,
    (∀ t ρ : ℝ, 0 ≤ t → t ≤ 1 → hfun t ≤ ρ → ρ ≤ 1 → L.a.br t ρ g - 2 * ρ * w ≤ s) ∧
    (∀ t ρ : ℝ, 0 ≤ t → t ≤ 1 → hfun t ≤ ρ → ρ ≤ 1 → L.b.br t ρ f - 2 * ρ * w' ≤ s') ∧
    ∀ U V U' V' : ℝ, 0 ≤ V → V ≤ U → 0 ≤ V' → V' ≤ U' → f ≤ Real.exp (-U) → g ≤ Real.exp (-U') →
      L.a.rest w q f U V + p * s + L.b.rest w' p g U' V' + q * s' ≤ L.y0

/-- The table of the text. -/
def table : List Line := [
  ⟨99430/100000, ⟨994/1000, 632/1000, 889/1000, 228/1000, 544/1000, 71/1000, 874/10000⟩,
    ⟨993/1000, 608/1000, 846/1000, 182/1000, 636/1000, 136/1000, 736/10000⟩⟩,
  ⟨148299/100000, ⟨1482/1000, 1002/1000, 1237/1000, 227/1000, 546/1000, 18/1000, 1037/10000⟩,
    ⟨1445/1000, 753/1000, 1027/1000, 180/1000, 639/1000, 157/1000, 694/10000⟩⟩,
  ⟨153314/100000, ⟨1524/1000, 982/1000, 1199/1000, 199/1000, 602/1000, 44/1000, 933/10000⟩,
    ⟨1504/1000, 845/1000, 1091/1000, 189/1000, 622/1000, 96/1000, 880/10000⟩⟩,
  ⟨168330/100000, ⟨1682/1000, 1194/1000, 1414/1000, 219/1000, 562/1000, 0, 994/10000⟩,
    ⟨1605/1000, 702/1000, 1048/1000, 178/1000, 644/1000, 163/1000, 675/10000⟩⟩,
  ⟨169144/100000, ⟨1685/1000, 1161/1000, 1370/1000, 204/1000, 592/1000, 10/1000, 991/10000⟩,
    ⟨1622/1000, 755/1000, 1079/1000, 181/1000, 638/1000, 128/1000, 796/10000⟩⟩,
  ⟨173049/100000, ⟨1729/1000, 1426/1000, 1622/1000, 195/1000, 379/1000, 0, 763/10000⟩,
    ⟨1586/1000, 461/1000, 893/1000, 169/1000, 661/1000, 208/1000, 756/10000⟩⟩,
  ⟨174924/100000, ⟨1736/1000, 1148/1000, 1351/1000, 198/1000, 604/1000, 12/1000, 1040/10000⟩,
    ⟨1685/1000, 809/1000, 1128/1000, 184/1000, 632/1000, 98/1000, 877/10000⟩⟩,
  ⟨184593/100000, ⟨1840/1000, 1325/1000, 1529/1000, 203/1000, 593/1000, 0, 945/10000⟩,
    ⟨1737/1000, 691/1000, 1077/1000, 182/1000, 636/1000, 135/1000, 843/10000⟩⟩,
  ⟨195195/100000, ⟨1950/1000, 1495/1000, 1715/1000, 219/1000, 562/1000, 0, 823/10000⟩,
    ⟨1798/1000, 589/1000, 1040/1000, 191/1000, 618/1000, 175/1000, 731/10000⟩⟩,
  ⟨210001/100000, ⟨2099/1000, 1703/1000, 1913/1000, 209/1000, 536/1000, 0, 740/10000⟩,
    ⟨1879/1000, 491/1000, 1007/1000, 197/1000, 605/1000, 195/1000, 613/10000⟩⟩,
  ⟨234111/100000, ⟨2340/1000, 2015/1000, 2195/1000, 179/1000, 485/1000, 0, 668/10000⟩,
    ⟨2004/1000, 357/1000, 959/1000, 199/1000, 602/1000, 193/1000, 618/10000⟩⟩,
  ⟨234227/100000, ⟨2341/1000, 1904/1000, 2109/1000, 204/1000, 592/1000, 0, 709/10000⟩,
    ⟨2045/1000, 484/1000, 1053/1000, 202/1000, 596/1000, 177/1000, 595/10000⟩⟩,
  ⟨262351/100000, ⟨26231/10000, 24525/10000, 26179/10000, 1653/10000, 2520/10000, 0, 393/10000⟩,
    ⟨21019/10000, 396/10000, 7984/10000, 1879/10000, 6242/10000, 2620/10000, 802/10000⟩⟩,
  ⟨271718/100000, ⟨26686/10000, 18026/10000, 20913/10000, 1947/10000, 6106/10000, 0, 812/10000⟩,
    ⟨25570/10000, 7171/10000, 13551/10000, 1718/10000, 5310/10000, 907/10000, 919/10000⟩⟩,
  ⟨312653/100000, ⟨31256/10000, 28213/10000, 30394/10000, 2180/10000, 3158/10000, 0, 600/10000⟩,
    ⟨24269/10000, 0, 8639/10000, 2047/10000, 5854/10000, 1669/10000, 2350/10000⟩⟩,
  ⟨453809/100000, ⟨45376/10000, 44278/10000, 45098/10000, 819/10000, 1251/10000, 0, 490/10000⟩,
    ⟨22764/10000, 0, 7989/10000, 2276/10000, 5447/10000, 1470/10000, 406/10000⟩⟩,
  ⟨707823/100000, ⟨707784/100000, 702465/100000, 705035/100000, 2569/100000, 4482/100000, 0, 4004/100000⟩,
    ⟨232540/100000, 0, 80606/100000, 23412/100000, 53175/100000, 11361/100000, 8463/100000⟩⟩,
  ⟨1189164/100000, ⟨1189159/100000, 1188546/100000, 1188751/100000, 3/100000, 0, 0, 2343/100000⟩,
    ⟨227374/100000, 0, 78292/100000, 23940/100000, 52119/100000, 9185/100000, 6428/100000⟩⟩,
  ⟨7547387/100000, ⟨7547379/100000, 7547183/100000, 7547372/100000, 188/100000, 0, 0, 437/100000⟩,
    ⟨251977/100000, 0, 88206/100000, 24811/100000, 50377/100000, 14350/100000, 14828/100000⟩⟩]

/-- The computer-assisted inequality for one kind. -/
theorem kindBound_table : ∀ L ∈ table, KindBound L := by
  sorry

theorem cond_table : ∀ L ∈ table, L.a.Cond ∧ L.b.Cond := by
  sorry

/-- The pairs of levels that Lemma `A:cor` treats. -/
def Corner (x y : ℝ) : Prop :=
  (1 - x ≤ 1 / 100 ∧ y ≤ 1 / 100) ∨ (y ≤ 9 / 10 ∧ 1 - x ≤ y / 10)

/-- Part (b) of Proposition `A:cert`: one of the bounds works for every other pair of levels. -/
theorem cover : ∀ x y : ℝ, 0 ≤ y → y ≤ x → x ≤ 1 → Corner x y ∨
    x + y ≤ 1 - max (hfun x) (hfun y) - 1 / 100000 ∨
    √6 * (2 - x - y) ≤ 1 - max (hfun x) (hfun y) - 1 / 100000 ∨
    ∃ L ∈ table, L.y0 + L.a.Phi x + L.b.Phi y ≤ 1 - max (hfun x) (hfun y) - 1 / 100000 := by
  sorry

end TriangleGame.Row
